import Vane.Binary
import Vane.Float16
import Vane.TaskStream
import Vane.Hwx
import Vane.Register
import Vane.Reach
import Vane.Verify
import Vane.Lut
import Vane.Quant
import Vane.Conv

/-!
# Executable Formal ANE Hardware Machine Model (`Vane.Semantics.AneMachine`)

Pure, total, executable operational semantics for Apple ANE HWX task streams,
decoding real `.hwx` binaries directly through `Vane.Hwx.validateHwx`,
`Vane.TaskStream`, `Vane.Register`, and `Vane.Verify` (zero shadow formats).

Parameterized over a scalar arithmetic interface `AneScalar α`:
- Instantiated for IEEE-754 binary16 / `Float` execution (`AneScalar Float`)
  for live differential validation against M4 (H16) & M5 (H17) silicon (`vane sim-hwx`).
- Instantiable for exact rational arithmetic (`mkRatAneScalar`) for end-to-end
  CompCert-style simulation proofs (`Vane/Proofs/C5MachineSim.lean`).
-/

namespace Vane.Semantics.AneMachine

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Lut
open Vane.Quant
open Vane.Conv

-- ============================================================================
-- 1. Polymorphic Scalar Arithmetic Interface (`AneScalar α`)
-- ============================================================================

/-- Polymorphic scalar arithmetic interface for the executable ANE hardware model.
    Instantiated for `Float` (hardware binary16 / `rna16` rounding + exact LUT
    table interpolation) and constructible over `Rat` for exact simulation proofs. -/
class AneScalar (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α
  abs : α → α
  max : α → α → α
  min : α → α → α
  sqrt : α → α
  rsqrt : α → α
  relu : α → α
  roundOut : α → α
  ofNat : Nat → α
  ofInt : Int → α
  ofF16 : UInt16 → α
  ofF32 : UInt32 → α
  toF16 : α → UInt16
  evalLut : Array UInt16 → UInt16 → Option UInt16 → α → α
  ldexp : α → Int → α
  posInf : α
  negInf : α

/-- Hardware-faithful `Float` / IEEE-754 binary16 instance of `AneScalar`. -/
instance : AneScalar Float where
  zero := 0.0
  one := 1.0
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  abs := Float.abs
  max a b := if a >= b then a else b
  min a b := if a <= b then a else b
  sqrt := Float.sqrt
  rsqrt x := 1.0 / Float.sqrt x
  relu x := if x < 0.0 then 0.0 else x
  roundOut x := f16ToFloat (rna16 x)
  ofNat := Float.ofNat
  ofInt := Float.ofInt
  ofF16 := f16ToFloat
  ofF32 := f32BitsToFloat
  toF16 := rna16
  evalLut words preScaleBits shiftBits? x :=
    f16ToFloat (evalLutTable words preScaleBits shiftBits? (rna16 x))
  ldexp := Vane.Float16.ldexp
  posInf := Float.ofBits 0x7ff0000000000000
  negInf := Float.ofBits 0xfff0000000000000

/-- Exact rational conversion of a finite IEEE-754 binary16 bit pattern (non-finite maps to `0`). -/
def f16ToRat (h : UInt16) : Rat :=
  let sign := ((h >>> 15) &&& 1) == 1
  let exp := ((h >>> 10) &&& 0x1f).toNat
  let frac := (h &&& 0x03ff).toNat
  let mag : Rat :=
    if exp == 0 then
      (frac : Rat) / ((1 : Nat) <<< 24 : Rat)
    else if exp == 0x1f then
      0
    else
      let sig : Rat := ((1024 + frac : Nat) : Rat)
      let shift : Int := (exp : Int) - 25
      if shift >= 0 then sig * (((1 : Nat) <<< shift.toNat : Nat) : Rat)
      else sig / (((1 : Nat) <<< shift.natAbs : Nat) : Rat)
  if sign then -mag else mag

/-- Exact rational conversion of a finite IEEE-754 binary32 bit pattern (non-finite maps to `0`). -/
def f32ToRat (u : UInt32) : Rat :=
  let sign := ((u >>> 31) &&& 1) == 1
  let exp := ((u >>> 23) &&& 0xff).toNat
  let frac := (u &&& 0x7fffff).toNat
  let mag : Rat :=
    if exp == 0 then
      (frac : Rat) / ((1 : Nat) <<< 149 : Rat)
    else if exp == 0xff then
      0
    else
      let sig : Rat := (((1 <<< 23) + frac : Nat) : Rat)
      let shift : Int := (exp : Int) - 150
      if shift >= 0 then sig * (((1 : Nat) <<< shift.toNat : Nat) : Rat)
      else sig / (((1 : Nat) <<< shift.natAbs : Nat) : Rat)
  if sign then -mag else mag

/-- Exact rational scaling `r * 2^e`. -/
def ldexpRat (r : Rat) (e : Int) : Rat :=
  if e >= 0 then r * (((1 : Nat) <<< e.toNat : Nat) : Rat)
  else r / (((1 : Nat) <<< e.natAbs : Nat) : Rat)

/-- Construct an exact `AneScalar Rat` instance with pluggable transcendental/LUT oracles
    (for exact CompCert-style simulation proofs in `Vane/Proofs/C5MachineSim.lean`). -/
@[instance_reducible] def mkRatAneScalar
    (sqrtFn : Rat → Rat := fun _ => 0)
    (rsqrtFn : Rat → Rat := fun _ => 0)
    (lutFn : Array UInt16 → UInt16 → Option UInt16 → Rat → Rat := fun _ _ _ x => x) :
    AneScalar Rat where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  abs x := if x < 0 then -x else x
  max a b := if a >= b then a else b
  min a b := if a <= b then a else b
  sqrt := sqrtFn
  rsqrt := rsqrtFn
  relu x := if x < 0 then 0 else x
  roundOut x := x
  ofNat n := (n : Rat)
  ofInt i := (i : Rat)
  ofF16 := f16ToRat
  ofF32 := f32ToRat
  toF16 _ := 0
  evalLut := lutFn
  ldexp := ldexpRat
  posInf := 0
  negInf := 0

-- ============================================================================
-- 2. Hardware Constants, Machine Memory, Hazard Tracker & Stats
-- ============================================================================

/-- ANE on-chip L2 SRAM capacity (2 MiB). -/
def aneL2CapacityBytes : Nat := 2 * 1024 * 1024

/-- DMA cache-line alignment in bytes (64B). -/
def aneDmaLineBytes : Nat := 64

/-- Standalone / fused NE LUT table size in bytes (128B = 64 x u16). -/
def aneLutTableBytes : Nat := 128

/-- Maximum hardware kernel chunk size (64 KiB). -/
def aneMaxKernelChunkBytes : Nat := 0x10000

/-- Maximum tasks per HWX task stream. -/
def aneMaxTasks : Nat := 256

/-- Memory state of the ANE hardware machine over scalar domain `α`.
    Every fp16-backed buffer (`surfaces`, `l2`, `scratch`) is addressed by exact
    2-byte-aligned byte offsets and strictly bounds-checked against its capacity. -/
structure AneMem (α : Type) where
  /-- DMA-BUF surfaces in HWX surface order (inputs + output). -/
  surfaces : Array (Array α)
  /-- Validated HWX surface byte capacities (`surf.span`, bounds-checked on every access). -/
  surfaceCaps : Array Nat
  /-- Direction (`.input` = read-only, `.output` = read/write) for each HWX surface. -/
  surfaceDirs : Array SurfaceDirection
  /-- 2 MiB on-chip L2 SRAM (dynamically grown up to `aneL2CapacityBytes / 2` elements). -/
  l2 : Array α
  /-- BAR 3 DRAM scratch buffer (`scratchCap / 2` elements). -/
  scratch : Array α
  /-- BAR 3 DRAM scratch byte capacity (`0` when no `__DATA,__bss` section). -/
  scratchCap : Nat
  /-- Raw `__KERN_0,__kern_0` bytes directly from the parsed HWX binary. -/
  kern : ByteArray
  deriving Inhabited

/-- Execution statistics and engine telemetry collected during HWX simulation. -/
structure SimStats where
  tasksExecuted : Nat := 0
  neConvTasks : Nat := 0
  neActTasks : Nat := 0
  neMatmulTasks : Nat := 0
  neViewTasks : Nat := 0
  peOpTasks : Nat := 0
  pePoolTasks : Nat := 0
  peReduceTasks : Nat := 0
  nePoolTasks : Nat := 0
  neChannelReduceTasks : Nat := 0
  peakL2Bytes : Nat := 0
  peakScratchBytes : Nat := 0
  hazardChecks : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Explicit S1–S5 barrier / dependency hazard tracker across ANE pipelines (NE, PE, DMA).
    Maintains decoded per-task footprints and incremental forward happens-before reachability
    tables (`hbReach`, `hblReach`) matching `Vane.Verify`'s S1–S5 ordering rules. -/
structure HazardTracker where
  footprints : Array VerifiedTaskFootprint := #[]
  /-- `hbReach[i][k] = true` iff whole-task happens-before `HB(k, i)` holds (`k < i`). -/
  hbReach : Array (Array Bool) := #[]
  /-- `hblReach[i][k] = true` iff L2 happens-before `HBL(k, i)` holds (`k < i`). -/
  hblReach : Array (Array Bool) := #[]
  latestNe : Option Nat := none
  latestPe : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Full mutable hardware state threaded through `execTask` / `execTasks`. -/
structure AneState (α : Type) where
  info : HwxInfo
  totalTasks : Nat
  mem : AneMem α
  hazard : HazardTracker := {}
  stats : SimStats := {}

-- ============================================================================
-- 3. Pure Byte / FP16 Conversion & Bounds-Checked Memory Primitives
-- ============================================================================

/-- Decode raw little-endian fp16 bytes into an array of `α` scalars. -/
def decodeFp16Buffer {α : Type} [AneScalar α] (bs : ByteArray) (expectedMinBytes : Nat) (label : String) :
    Except String (Array α) := do
  if bs.size % 2 != 0 then
    throw s!"{label}: byte length {bs.size} is not a multiple of 2"
  if bs.size < expectedMinBytes then
    throw s!"{label}: byte length {bs.size} < required surface span {expectedMinBytes}"
  let n := bs.size / 2
  let mut out : Array α := Array.mkEmpty n
  for i in [:n] do
    let h ← readU16LE bs (2 * i)
    out := out.push (AneScalar.ofF16 h)
  pure out

/-- Encode an array of `α` scalars into raw little-endian fp16 bytes (exact `byteLen` bytes). -/
def encodeFp16Buffer {α : Type} [AneScalar α] (arr : Array α) (byteLen : Nat) : ByteArray := Id.run do
  let n := byteLen / 2
  let mut out := ByteArray.emptyWithCapacity byteLen
  for i in [:n] do
    let v : α := if h : i < arr.size then arr[i] else AneScalar.zero
    out := pushU16LE out (AneScalar.toF16 v)
  return out

/-- Bounds-checked fp16 element read from a typed backing array with byte capacity `cap`. -/
def readElemChecked {α : Type} [AneScalar α]
    (buf : Array α) (cap byteOff : Nat) (label : String) : Except String α := do
  if byteOff % 2 != 0 then
    throw s!"trap (misaligned read): {label} byte offset {toHex byteOff} is not 2-byte aligned"
  if byteOff + 2 > cap then
    throw s!"trap (OOB read): {label} byte offset {toHex byteOff} + 2 exceeds capacity {cap}"
  let idx := byteOff / 2
  if h : idx < buf.size then
    pure buf[idx]
  else
    pure AneScalar.zero

/-- Bounds-checked fp16 element write into a backing array (growing on demand up to `cap / 2` for L2). -/
def writeElemChecked {α : Type} [AneScalar α]
    (buf : Array α) (cap byteOff : Nat) (val : α) (label : String) : Except String (Array α) := do
  if byteOff % 2 != 0 then
    throw s!"trap (misaligned write): {label} byte offset {toHex byteOff} is not 2-byte aligned"
  if byteOff + 2 > cap then
    throw s!"trap (OOB write): {label} byte offset {toHex byteOff} + 2 exceeds capacity {cap}"
  let idx := byteOff / 2
  let mut b := buf
  if idx >= b.size then
    let newSize := min (cap / 2) (max (idx + 1) (min (cap / 2) (b.size + 4096)))
    b := b ++ Array.replicate (newSize - b.size) AneScalar.zero
  if h : idx < b.size then
    pure (b.set idx val)
  else
    throw s!"trap (OOB write): {label} index {idx} exceeds buffer size {b.size}"

/-- Bounds-checked memory region descriptor for unified reading/writing across Surface, Scratch, and L2. -/
inductive MemRegion where
  | surface (idx : Nat) (shortName : String)
  | scratch
  | l2
  deriving Repr, BEq

def MemRegion.label : MemRegion → String
  | .surface idx nm => s!"surface[{idx}]({nm})"
  | .scratch => "scratch(__DATA,__bss)"
  | .l2 => "L2(2MiB)"

def readRegionElem {α : Type} [AneScalar α]
    (mem : AneMem α) (reg : MemRegion) (byteOff : Nat) : Except String α :=
  match reg with
  | .surface idx nm =>
    if h : idx < mem.surfaces.size then
      let cap := mem.surfaceCaps.getD idx 0
      readElemChecked mem.surfaces[idx] cap byteOff s!"surface[{idx}]({nm})"
    else
      throw s!"trap (invalid surface): index {idx} out of range {mem.surfaces.size}"
  | .scratch =>
    readElemChecked mem.scratch mem.scratchCap byteOff "scratch(__DATA,__bss)"
  | .l2 =>
    readElemChecked mem.l2 aneL2CapacityBytes byteOff "L2(2MiB)"

/-- Linearly extract the writable backing array & capacity for `reg` from `mem`
    (clearing the slot temporarily so in-loop `set` operates with refcount 1). -/
def takeRegionBuf {α : Type} (mem : AneMem α) (reg : MemRegion) :
    Except String (AneMem α × Array α × Nat) :=
  match reg with
  | .surface idx nm =>
    if h : idx < mem.surfaces.size then do
      let dir := mem.surfaceDirs.getD idx .input
      if dir != .output then
        throw s!"trap (read-only surface write): cannot write to input surface[{idx}]({nm})"
      let buf := mem.surfaces[idx]
      let cap := mem.surfaceCaps.getD idx 0
      pure ({ mem with surfaces := mem.surfaces.set idx #[] }, buf, cap)
    else
      throw s!"trap (invalid surface): index {idx} out of range {mem.surfaces.size}"
  | .scratch =>
    pure ({ mem with scratch := #[] }, mem.scratch, mem.scratchCap)
  | .l2 =>
    pure ({ mem with l2 := #[] }, mem.l2, aneL2CapacityBytes)

/-- Put an updated writable backing array back into `mem`. -/
def putRegionBuf {α : Type} (mem : AneMem α) (reg : MemRegion) (buf : Array α) : AneMem α :=
  match reg with
  | .surface idx _ =>
    if h : idx < mem.surfaces.size then
      { mem with surfaces := mem.surfaces.set idx buf }
    else
      mem
  | .scratch => { mem with scratch := buf }
  | .l2 => { mem with l2 := buf }

-- ============================================================================
-- 4. Register Decoding Helpers (Directly Using `Vane.Register` & `Vane.Verify`)
-- ============================================================================

private def findWrite (writes : Array DecodedWrite) (addr : Nat) : Option DecodedWrite :=
  writes.find? (fun w => w.byteAddr == addr)

private def requireWrite (writes : Array DecodedWrite) (addr : Nat) (label : String) :
    Except String DecodedWrite :=
  match findWrite writes addr with
  | some w => pure w
  | none => throw s!"trap (missing register): {label} ({toHex addr})"

private def findSurfaceIdx (info : HwxInfo) (surf : ValidatedSurface) : Nat := Id.run do
  for i in [:info.surfaces.size] do
    if info.surfaces[i]!.sect.addr == surf.sect.addr then
      return i
  return 0

private def resolveBarPair (info : HwxInfo) (writes : Array DecodedWrite)
    (loAddr hiAddr : Nat) (loName hiName ctx : String) :
    Except String (UInt8 × BarTarget × Nat) := do
  let wLo ← requireWrite writes loAddr loName
  let wHi ← requireWrite writes hiAddr hiName
  let some loSlot := wLo.barSlot
    | throw s!"{ctx}: {loName} ({toHex loAddr}) missing BAR slot"
  let some hiSlot := wHi.barSlot
    | throw s!"{ctx}: {hiName} ({toHex hiAddr}) missing BAR slot"
  if loSlot != hiSlot then
    throw s!"{ctx}: {loName}/{hiName} BAR slot mismatch ({loSlot} != {hiSlot})"
  let tgt ← resolveBarTarget info loSlot
  let off : Nat := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  pure (loSlot, tgt, off)

private def barTargetToMemRegion (info : HwxInfo) (tgt : BarTarget) (allowInput allowOutput : Bool)
    (ctx : String) : Except String (MemRegion × BarResource × Nat) :=
  match tgt with
  | .surface s => do
    if s.direction == .input && !allowInput then
      throw s!"{ctx}: unexpected input surface '{s.shortName}' on write port"
    if s.direction == .output && !allowOutput then
      throw s!"{ctx}: unexpected output surface '{s.shortName}' on read port"
    let idx := findSurfaceIdx info s
    let cap := min s.span.toNat s.sect.size.toNat
    pure (.surface idx s.shortName, .surface idx s.shortName, cap)
  | .scratch sc =>
    pure (.scratch, .scratch, sc.size.toNat)
  | .kernel _ =>
    throw s!"{ctx}: unexpected __KERN_0 target on data port"
  | .configZero =>
    throw s!"{ctx}: zero BAR target on data port"

structure DecodedSrcCfg where
  isL2 : Bool
  waitNe5 : Bool
  waitPe22 : Bool
  handoffNe : Bool
  handoffPe : Bool
  deriving Repr, BEq

def decodeSrcCfg (name : String) (word : UInt32) (isFirst hasPriorNe hasPriorPe : Bool)
    (ctx : String) : Except String DecodedSrcCfg := do
  let layout := portCfgMultiLayout name
  let mode ← decodeFieldChecked layout word "mode"
  if mode != portModeL2 && mode != portModeDma then
    throw s!"{ctx}: {name} illegal port mode {mode}"
  let isL2 := mode == portModeL2
  let wNe5 := (← decodeFieldChecked layout word "waitNe5") == 1
  let wPe22 := (← decodeFieldChecked layout word "waitPe22") == 1
  let hNe := (← decodeFieldChecked layout word "handoffNe") == 1
  let hPe := (← decodeFieldChecked layout word "handoffPe") == 1
  if isFirst then
    if isL2 then
      throw s!"trap (S2 first-task L2 read): {ctx} {name} cannot use L2-resident mode=0 on first task"
    pure { isL2 := false, waitNe5 := false, waitPe22 := false, handoffNe := false, handoffPe := false }
  else
    if !isL2 && (hNe || hPe) then
      throw s!"trap (S5 illegal handoff): {ctx} {name} in DMA mode=2 must not set L2 handoff bits"
    if wNe5 && !hasPriorNe then
      throw s!"trap (S5 dangling wait): {ctx} {name} sets waitNe5 with no prior NE task"
    if wPe22 && !hasPriorPe then
      throw s!"trap (S5 dangling wait): {ctx} {name} sets waitPe22 with no prior PE task"
    if hNe && !hasPriorNe then
      throw s!"trap (S5 dangling handoff): {ctx} {name} sets handoffNe with no prior NE task"
    if hPe && !hasPriorPe then
      throw s!"trap (S5 dangling handoff): {ctx} {name} sets handoffPe with no prior PE task"
    pure { isL2 := isL2, waitNe5 := wNe5, waitPe22 := wPe22, handoffNe := hNe, handoffPe := hPe }

def decodeResCfg (word : UInt32) (isLast : Bool) (ctx : String) : Except String (Bool × Bool) := do
  let mode ← decodeFieldChecked resCfgMultiLayout word "mode"
  if mode != portModeL2 && mode != portModeDma then
    throw s!"{ctx}: resCfg illegal port mode {mode}"
  let isL2 := mode == portModeL2
  let direct := (← decodeFieldChecked resCfgMultiLayout word "direct") == 1
  if isLast && isL2 then
    throw s!"trap (S2 final-task L2 write): {ctx} final task resCfg cannot leave output L2-resident"
  if isL2 && direct then
    throw s!"trap (S2 resCfg): {ctx} L2-resident resCfg must have direct=0"
  pure (isL2, direct)

private def decodeSrcDepFields (writes : Array DecodedWrite) (depAddr : Nat) (name : String) :
    Except String (Nat × Nat) := do
  match findWrite writes depAddr with
  | none => pure (0, 0)
  | some w =>
    let dk := (← decodeFieldChecked (srcDepMultiLayout name) w.value "depKind").toNat
    let dd := (← decodeFieldChecked (srcDepMultiLayout name) w.value "depDist").toNat
    pure (dk, dd)

private def decodeHeaderMeta (task : DecodedTask) (ctx : String) :
    Except String (Nat × Nat × UInt32 × Option Nat) := do
  if task.header.size != 9 && task.header.size != 10 then
    throw s!"{ctx}: invalid header length {task.header.size}"
  let h0 := task.header[0]!
  let h7 := task.header[7]!
  let h8 := task.header[8]!
  let taskId := (← decodeFieldChecked taskHeader0Layout h0 "taskId").toNat
  let (ene, extProd?) ←
    if task.header.size == 10 then
      let e := (← decodeFieldChecked taskHeader8ExtLayout h8 "ene").toNat
      pure (e, some task.header[9]!.toNat)
    else
      let e := (← decodeFieldChecked taskHeader8MultiLayout h8 "ene").toNat
      pure (e, none)
  pure (taskId, ene, h7, extProd?)

-- ============================================================================
-- 5. Geometry Helpers (Mirroring ANE Hardware Address Generators)
-- ============================================================================

private def mCeilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

private def mGroupBlocks (isDepthwise : Bool) (cout f effOcg g : Nat) : Array (Nat × Nat) := Id.run do
  if isDepthwise && f == 4 then
    let mut blocks : Array (Nat × Nat) := #[]
    let mut o := g
    while o < cout do
      blocks := blocks.push (o, 1)
      o := o + 16
    return blocks
  let groups := (1 : Nat) <<< f
  let blk := (1 : Nat) <<< effOcg
  let round := groups * blk
  if round == 0 then return #[]
  let full := cout / round
  let rem := cout % round
  let mut blocks : Array (Nat × Nat) := Array.mkEmpty (full + 1)
  for r in [:full] do
    blocks := blocks.push (r * round + g * blk, blk)
  if rem > 0 then
    let base := rem / groups
    let extra := rem % groups
    let lastSize := base + (if g < extra then 1 else 0)
    let lastStart := g * base + min g extra
    if lastSize > 0 then
      blocks := blocks.push (full * round + lastStart, lastSize)
  return blocks

private def mConvInRows (kernelSize fullH stride pt hout th : Nat) : Nat := Id.run do
  if th == 0 || hout == 0 then return 0
  if kernelSize == 1 then return min th fullH
  let rk := alignUp 3 stride
  let nTiles := mCeilDiv hout th
  let mut best := 0
  for i in [:nTiles] do
    let y0 := i * th
    let y1 := min hout (y0 + th)
    if y1 > y0 then
      let hi := min fullH ((y1 - 1) * stride + rk - pt)
      let lo := y0 * stride - pt
      let rows := hi - lo
      if rows > best then best := rows
  return best

private def mPoolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat := Id.run do
  if th == 0 || oh == 0 then return 0
  let ke := if isNe then alignUp kh sh else max kh sh
  let nTiles := mCeilDiv oh th
  let mut best := 0
  for i in [:nTiles] do
    let o0 := i * th
    let o1 := min oh (o0 + th)
    if o1 > o0 then
      let lo := o0 * sh - pt
      let hi := min usedH ((o1 - 1) * sh + ke - pt)
      let rows := hi - lo
      if rows > best then best := rows
  return best

private def mPeDirectResBytes (outC drow th : Nat) : Nat :=
  alignUp (max 2048 (min (outC * drow * th) (4 * drow * th))) aneDmaLineBytes

/-- Decoded 5D address descriptor for a source or result port (L2 or DRAM). -/
structure PortDesc where
  region : MemRegion
  isL2 : Bool
  baseOff : Nat
  rowStride : Nat
  planeStride : Nat
  dStride : Nat := 0
  nStride : Nat := 0
  deriving Repr, BEq

/-- Compute exact byte offset for coordinate `(n, d, c, y, x)` on a `PortDesc`.
    - L2-resident layout: `base + n * nStride + d * dStride + y * rowStride + c * planeStride + 2 * x`
      (where `planeStride = chanStride`, `rowStride = C * chanStride`).
    - DRAM layout: `base + n * nStride + d * dStride + c * planeStride + y * rowStride + 2 * x`. -/
def PortDesc.byteOffset (p : PortDesc) (n d c y x : Nat) : Nat :=
  p.baseOff + n * p.nStride + d * p.dStride + c * p.planeStride + y * p.rowStride + 2 * x

/-- Decode a standard 3D `(C, H, W)` L2 or DRAM source port, returning `(portDesc, l2Access, dramAccess?)`. -/
def decodeSrcPort3D
    (info : HwxInfo) (writes : Array DecodedWrite) (cfg : DecodedSrcCfg)
    (c h w stageBytes : Nat)
    (baseAddr chsAddr rowAddr dmaLoAddr dmaHiAddr dmaRowAddr dmaPlaneAddr : Nat)
    (l2Role stageRole : L2AccessRole) (dramPort : DramAccessPort) (ctx : String) :
    Except String (PortDesc × VerifiedL2Access × Option VerifiedDramAccess) := do
  let wBase ← requireWrite writes baseAddr s!"{ctx} base"
  let wChs ← requireWrite writes chsAddr s!"{ctx} chanStride"
  let wRow ← requireWrite writes rowAddr s!"{ctx} rowStride"
  let l2Base := wBase.value.toNat
  let chs := wChs.value.toNat
  let row := wRow.value.toNat
  if cfg.isL2 then
    let l2Bytes := alignUp (h * row) aneDmaLineBytes
    let pd : PortDesc := { region := .l2, isL2 := true, baseOff := l2Base, rowStride := row, planeStride := chs }
    pure (pd, { lo := l2Base, hi := l2Base + l2Bytes, isWrite := false, role := l2Role }, none)
  else
    let (_, tgt, off) ← resolveBarPair info writes dmaLoAddr dmaHiAddr "srcBaseLo" "srcBaseHi" ctx
    let (reg, resId, cap) ← barTargetToMemRegion info tgt true false ctx
    let dmaRow := match findWrite writes dmaRowAddr with | some wr => wr.value.toNat | none => 0
    let dmaPlane := match findWrite writes dmaPlaneAddr with | some wr => wr.value.toNat | none => 0
    if off % aneDmaLineBytes != 0 then
      throw s!"trap (DMA alignment): {ctx} base offset {toHex off} is not 64B-aligned"
    if dmaRow % aneDmaLineBytes != 0 || dmaPlane % aneDmaLineBytes != 0 then
      throw s!"trap (DMA alignment): {ctx} strides ({dmaRow}, {dmaPlane}) not 64B-aligned"
    if h > 1 && dmaRow < alignUp (2 * w) aneDmaLineBytes then
      throw s!"trap (DMA stride): {ctx} rowStride {dmaRow} < 64B-aligned row width for W={w}"
    if c > 1 && dmaPlane < h * (if h > 1 then dmaRow else alignUp (2 * w) aneDmaLineBytes) then
      throw s!"trap (DMA stride): {ctx} planeStride {dmaPlane} too small for H={h}, W={w}"
    let rawExt := 2 * w + (h - 1) * dmaRow + (c - 1) * dmaPlane
    let ext := alignUp rawExt aneDmaLineBytes
    if off + ext > cap then
      throw s!"trap (DMA OOB): {ctx} read [{toHex off}, {toHex (off + ext)}) exceeds {reg.label} capacity {cap}"
    let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := dmaRow, planeStride := dmaPlane }
    let l2Acc : VerifiedL2Access := { lo := l2Base, hi := l2Base + stageBytes, isWrite := true, role := stageRole }
    let dramAcc : VerifiedDramAccess := { resource := resId, lo := off, hi := off + ext, isWrite := false, port := dramPort }
    pure (pd, l2Acc, some dramAcc)

/-- Decode a standard 3D `(C, H, W)` L2 or DRAM result port, returning `(portDesc, l2Access, dramAccess?)`. -/
def decodeResPort3D
    (info : HwxInfo) (writes : Array DecodedWrite) (resIsL2 : Bool)
    (c h w stageBytes : Nat) (ctx : String) :
    Except String (PortDesc × VerifiedL2Access × Option VerifiedDramAccess) := do
  let wBase ← requireWrite writes regResBase s!"{ctx} resBase"
  let l2Base := wBase.value.toNat
  if resIsL2 then
    let wChs ← requireWrite writes regResChanStride s!"{ctx} resChanStride"
    let wRow ← requireWrite writes regResRowStride s!"{ctx} resRowStride"
    let chs := wChs.value.toNat
    let row := wRow.value.toNat
    let l2Bytes := alignUp (h * row) aneDmaLineBytes
    let pd : PortDesc := { region := .l2, isL2 := true, baseOff := l2Base, rowStride := row, planeStride := chs }
    pure (pd, { lo := l2Base, hi := l2Base + l2Bytes, isWrite := true, role := .resL2 }, none)
  else
    let (_, tgt, off) ← resolveBarPair info writes regResBaseLo regResBaseHi "resBaseLo" "resBaseHi" ctx
    let (reg, resId, cap) ← barTargetToMemRegion info tgt false true ctx
    let dmaRow := match findWrite writes regResDmaRowStride with | some wr => wr.value.toNat | none => 0
    let dmaPlane := match findWrite writes regResDmaPlaneStride with | some wr => wr.value.toNat | none => 0
    if off % aneDmaLineBytes != 0 then
      throw s!"trap (DMA alignment): {ctx} res base offset {toHex off} is not 64B-aligned"
    if dmaRow % aneDmaLineBytes != 0 || dmaPlane % aneDmaLineBytes != 0 then
      throw s!"trap (DMA alignment): {ctx} res strides ({dmaRow}, {dmaPlane}) not 64B-aligned"
    if h > 1 && dmaRow < alignUp (2 * w) aneDmaLineBytes then
      throw s!"trap (DMA stride): {ctx} res rowStride {dmaRow} < 64B-aligned row width for W={w}"
    if c > 1 && dmaPlane < h * (if h > 1 then dmaRow else alignUp (2 * w) aneDmaLineBytes) then
      throw s!"trap (DMA stride): {ctx} res planeStride {dmaPlane} too small for H={h}, W={w}"
    let rawExt := 2 * w + (h - 1) * dmaRow + (c - 1) * dmaPlane
    let ext := alignUp rawExt aneDmaLineBytes
    if off + ext > cap then
      throw s!"trap (DMA OOB): {ctx} write [{toHex off}, {toHex (off + ext)}) exceeds {reg.label} capacity {cap}"
    let cov := classifyStridedWriteCoverage 1 1 c h w off 0 0 dmaPlane dmaRow
    let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := dmaRow, planeStride := dmaPlane }
    let l2Acc : VerifiedL2Access := { lo := l2Base, hi := l2Base + stageBytes, isWrite := true, role := .resStage }
    let dramAcc : VerifiedDramAccess := { resource := resId, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov }
    pure (pd, l2Acc, some dramAcc)

-- ============================================================================
-- 6. S1–S5 Incremental Barrier & Hazard Tracker
-- ============================================================================

/-- Check intra-task L2 bounds (`< 2 MiB`), 64B alignment, and write-conflict disjointness
    (shared read/read L2 accesses such as `Add(x, x)` are legal, mirroring `Vane.Verify.vCheckTaskL2Accesses`). -/
def checkIntraTaskL2 (accs : Array VerifiedL2Access) (ctx : String) : Except String Nat := do
  let mut peak := 0
  for i in [:accs.size] do
    let a := accs[i]!
    if a.lo >= a.hi then
      throw s!"trap (L2 empty range): {ctx} {a.role.name} [{toHex a.lo}, {toHex a.hi})"
    if a.hi > aneL2CapacityBytes then
      throw s!"trap (L2 OOB): {ctx} {a.role.name} [{toHex a.lo}, {toHex a.hi}) exceeds 2 MiB SRAM ({aneL2CapacityBytes}B)"
    if a.lo % aneDmaLineBytes != 0 then
      throw s!"trap (L2 alignment): {ctx} {a.role.name} base {toHex a.lo} is not 64B-aligned"
    if a.hi > peak then peak := a.hi
    for j in [i + 1 : accs.size] do
      let b := accs[j]!
      if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
        throw s!"trap (intra-task L2 overlap): {ctx} {a.role.name} [{toHex a.lo}, {toHex a.hi}) overlaps {b.role.name} [{toHex b.lo}, {toHex b.hi})"
  pure peak

/-- Check intra-task BAR 3 scratch read/write or write/write overlap. -/
def checkIntraTaskScratch (accs : Array VerifiedDramAccess) (ctx : String) : Except String Nat := do
  let mut peak := 0
  for i in [:accs.size] do
    let a := accs[i]!
    if a.resource == .scratch && a.hi > peak then peak := a.hi
    for j in [i + 1 : accs.size] do
      let b := accs[j]!
      if a.resource == .scratch && b.resource == .scratch && (a.isWrite || b.isWrite) &&
         vIntervalsOverlap a.lo a.hi b.lo b.hi then
        throw s!"trap (S5 intra-task scratch hazard): {ctx} {a.port.name} [{toHex a.lo}, {toHex a.hi}) overlaps {b.port.name} [{toHex b.lo}, {toHex b.hi})"
  pure peak

/-- Record task `i`'s footprint into `HazardTracker`, incrementally extending the forward
    HB / HBL reachability rows in O(i^2) and verifying ALL S1–S5 L2/DRAM hazard & coherence
    invariants against all prior tasks `k < i`. Traps with `Except.error` on any violation. -/
def checkAndRecordHazards
    (ht : HazardTracker) (fp : VerifiedTaskFootprint) (ctx : String) :
    Except String (HazardTracker × Nat × Nat × Nat) := do
  let peakL2 ← checkIntraTaskL2 fp.l2Accesses ctx
  let peakScratch ← checkIntraTaskScratch fp.dramAccesses ctx

  let i := ht.footprints.size
  let fps := ht.footprints.push fp
  let latestNe := ht.latestNe
  let latestPe := ht.latestPe

  -- Direct incoming edges `stepHB(j, i)` and `stepHBL(j, i)` for `j < i`
  let hbDirect : Array Bool := Array.ofFn (n := i) fun jFin =>
    let j := jFin.val
    let tj := fps[j]!
    let poPe := fp.engine == .pe && latestPe == some j
    let poNeComp := fp.engine == .ne && tj.engine == .ne && latestNe == some j && tj.isNeCompute && fp.isNeCompute
    let w5 := tj.engine == .ne && (fp.sync.src1WaitNe5 || (fp.engine == .pe && fp.sync.src2WaitNe5))
    let wPe := tj.engine == .pe && latestPe == some j && (fp.sync.src1WaitPe22 || (fp.engine == .pe && fp.sync.src2WaitPe22))
    let depNonRaw :=
      j + 1 == i && fp.sync.hasSrc1Dma &&
      (fp.sync.src1DepKind == 1 || fp.sync.src1DepKind == 2) &&
      fp.sync.src1DepDist == 0 &&
      !vSrc1DramReadsFromWrite tj fp
    poPe || poNeComp || w5 || wPe || depNonRaw

  let hblDirect : Array Bool := Array.ofFn (n := i) fun jFin =>
    let j := jFin.val
    hbDirect[j]! || (fp.engine == .ne && latestNe == some j)

  -- Transitive incoming reachability row for task `i` (exact for strictly forward DAGs!)
  let hbRowI : Array Bool := Array.ofFn (n := i) fun kFin =>
    let k := kFin.val
    if hbDirect[k]! then true
    else Id.run do
      for j in [k + 1 : i] do
        if hbDirect[j]! && (ht.hbReach[j]!)[k]! then
          return true
      return false

  let hblRowI : Array Bool := Array.ofFn (n := i) fun kFin =>
    let k := kFin.val
    if hblDirect[k]! then true
    else Id.run do
      for j in [k + 1 : i] do
        if hblDirect[j]! && (ht.hblReach[j]!)[k]! then
          return true
      return false

  let hbReach' := ht.hbReach.push hbRowI
  let hblReach' := ht.hblReach.push hblRowI

  let hbFn : Nat → Nat → Bool := fun x y =>
    if h1 : y < hbReach'.size then
      let row := hbReach'[y]
      if h2 : x < row.size then row[x] else false
    else false
  let hbEq : Nat → Nat → Bool := fun x y => x == y || hbFn x y

  let hblFn : Nat → Nat → Bool := fun x y =>
    if h1 : y < hblReach'.size then
      let row := hblReach'[y]
      if h2 : x < row.size then row[x] else false
    else false
  let hblEq : Nat → Nat → Bool := fun x y => x == y || hblFn x y

  let mut checks := 1

  -- 1. Live L2-resident read integrity for task `i`
  for b in fp.l2Accesses do
    if b.role == .src1L2 || b.role == .src2L2 then
      checks := checks + 1
      let mut latestWriter? : Option (Nat × VerifiedL2Access) := none
      for k in [:i] do
        for a in fps[k]!.l2Accesses do
          if a.isWrite && vIntervalsOverlap a.lo a.hi b.lo b.hi then
            latestWriter? := some (k, a)
      match latestWriter? with
      | none =>
        throw s!"trap (S5 L2 integrity): {ctx} {b.role.name} [{toHex b.lo}, {toHex b.hi}) has no prior L2 producer"
      | some (p, a) =>
        if a.role != .resL2 || a.lo != b.lo || a.hi != b.hi then
          throw s!"trap (S5 L2 integrity): {ctx} {b.role.name} [{toHex b.lo}, {toHex b.hi}) overwritten by task {p} {a.role.name} [{toHex a.lo}, {toHex a.hi})"

  -- 2. Pairwise L2 & DRAM hazard verification against all prior tasks `k < i`
  for k in [:i] do
    let tk := fps[k]!
    -- 2a. L2 pairs
    for a in tk.l2Accesses do
      for b in fp.l2Accesses do
        if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          checks := checks + 1
          let handoff2 : Bool :=
            a.isWrite &&
            ((b.role == .src1L2 && fp.sync.src1HandoffNe) ||
             (b.role == .src2L2 && fp.sync.src2HandoffNe)) &&
            match latestNe with | some j => hblEq k j | none => false
          let handoff3 : Bool :=
            a.isWrite && b.role == .src1L2 && fp.sync.src1HandoffPe &&
            match latestPe with | some j => hblEq k j | none => false
          let ordered : Bool :=
            if fp.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
              vSrc2Wait22 fp hbEq latestPe k || vSrc2Wait5 fps hbEq k i || vSrc2Kind fps hbEq k i ||
                (b.role == .src2L2 && handoff2)
            else if b.role == .src1Stage && a.role == .resStage then
              vSrc2Wait5 fps hbEq k i || vSrc2Wait22 fp hbEq latestPe k
            else
              hblFn k i || handoff2 || handoff3
          if !ordered then
            throw s!"trap (S5 L2 hazard): unordered conflict between task {k} ({a.role.name} [{toHex a.lo}, {toHex a.hi})) and task {i} ({b.role.name} [{toHex b.lo}, {toHex b.hi}))"

    -- 2b. DRAM pairs
    for a in tk.dramAccesses do
      for b in fp.dramAccesses do
        if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          checks := checks + 1
          let ordered : Bool :=
            if b.port == .kernel then
              a.isWrite && match fp.extProducerTask with | some p => hbEq k p | none => false
            else if fp.engine == .ne && b.port == .src1Dma then
              a.isWrite && vDramRawKind fps hbEq k i
            else if fp.engine == .pe && b.port == .src2Dma then
              vSrc2Kind fps hbEq k i || vSrc2Wait22 fp hbEq latestPe k || vSrc2Wait5 fps hbEq k i || vDramRawKind fps hbEq k i
            else if a.isWrite && !b.isWrite then
              hbFn k i || vDramRawKind fps hbEq k i
            else
              hbFn k i
          if !ordered then
            throw s!"trap (S5 DRAM hazard): unordered conflict on {a.resource.name} between task {k} ({a.port.name} [{toHex a.lo}, {toHex a.hi})) and task {i} ({b.port.name} [{toHex b.lo}, {toHex b.hi}))"
          if a.resource == .scratch && a.isWrite && !b.isWrite then
            if b.port == .src1Dma && !(fp.sync.src1DepKind == 1 || fp.sync.src1DepKind == 2) then
              throw s!"trap (S5 scratch coherence): task {i} src1Dma reading scratch [{toHex b.lo}, {toHex b.hi}) must set depKind in 1 or 2"
            if b.port == .src2Dma && !(fp.sync.src2DepKind == 1 || fp.sync.src2DepKind == 2) then
              throw s!"trap (S5 scratch coherence): task {i} src2Dma reading scratch [{toHex b.lo}, {toHex b.hi}) must set depKind in 1 or 2"

  -- 3. Scratch read coverage & [multiBatchRaw] coherence for task `i`
  for b in fp.dramAccesses do
    if b.resource == .scratch && !b.isWrite then
      checks := checks + 1
      if b.port == .src1Dma && !(fp.sync.src1DepKind == 1 || fp.sync.src1DepKind == 2) then
        throw s!"trap (S5 scratch coherence): task {i} src1Dma reading scratch requires depKind in 1 or 2"
      if b.port == .src2Dma && !(fp.sync.src2DepKind == 1 || fp.sync.src2DepKind == 2) then
        throw s!"trap (S5 scratch coherence): task {i} src2Dma reading scratch requires depKind in 1 or 2"
      if b.port == .kernel && fp.extProducerTask.isNone then
        throw s!"trap (S5 scratch coherence): task {i} kernel reading scratch requires extended header extProducerTask"
      let priorWriters := collectPriorScratchWriters fps b 0 i #[]
      if priorWriters.isEmpty then
        throw s!"trap (S5 uninitialized scratch): task {i} {b.port.name} reads uninitialized scratch [{toHex b.lo}, {toHex b.hi})"
      let writerIvs := effectiveCoveredIntervals (priorWriters.toList.map (fun (_, a) => a.coverage))
      if !intervalsCover writerIvs b.lo b.hi then
        throw s!"trap (S5 partial scratch coverage): task {i} {b.port.name} scratch read [{toHex b.lo}, {toHex b.hi}) has uninitialized gap"
      if fp.isMultiBatch then
        if b.port == .src1Dma && fp.sync.src1DepKind != 1 then
          throw s!"trap (S5 multiBatchRaw): multi-batch task {i} src1Dma reading scratch requires depKind=1"
        if b.port == .src2Dma && fp.sync.src2DepKind != 1 then
          throw s!"trap (S5 multiBatchRaw): multi-batch task {i} src2Dma reading scratch requires depKind=1"
      for idx in [:priorWriters.size] do
        let (p, a) := priorWriters[idx]!
        if fps[p]!.isMultiBatch then
          let mut laterCovs : List WriteCoverage := []
          for idx2 in [idx + 1 : priorWriters.size] do
            let (p2, a2) := priorWriters[idx2]!
            if p2 > p then laterCovs := a2.coverage :: laterCovs
          let laterIvs := effectiveCoveredIntervals laterCovs
          let clipLo := max a.lo b.lo
          let clipHi := min a.hi b.hi
          if !intervalsCover laterIvs clipLo clipHi then
            if b.port == .src1Dma && fp.sync.src1DepKind != 1 then
              throw s!"trap (S5 multiBatchRaw): task {i} src1Dma reading multi-batch scratch from task {p} requires depKind=1"
            if b.port == .src2Dma && fp.sync.src2DepKind != 1 then
              throw s!"trap (S5 multiBatchRaw): task {i} src2Dma reading multi-batch scratch from task {p} requires depKind=1"

  let (nextNe, nextPe) := match fp.engine with
    | .ne => (some i, latestPe)
    | .pe => (latestNe, some i)

  pure ({
    footprints := fps
    hbReach := hbReach'
    hblReach := hblReach'
    latestNe := nextNe
    latestPe := nextPe
  }, peakL2, peakScratch, checks)

-- ============================================================================
-- 7. Per-Engine Hardware Execution Kernels (All 9 Decoded Task Kinds)
-- ============================================================================

/-- Decode signed 8-bit integer byte into `Int`. -/
private def s8ToInt (b : UInt8) : Int :=
  if b.toNat >= 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- Bounds-check a contiguous read of `need` bytes starting at `pos` against `chunkEnd`. -/
private def checkChunkBounds (pos need chunkEnd : Nat) (what ctx : String) : Except String Unit :=
  if pos + need > chunkEnd then
    throw s!"trap (kernel chunk OOB): {ctx} {what} [{pos}, {pos + need}) exceeds chunkEnd {chunkEnd}"
  else
    pure ()

/-- Engine 1: Static NE Convolution (`1x1`, `3x3` dense/depthwise, stride 1/2,
    fp16 + `int8`/`uint8`/`int4`/`uint4`/`pal1`/`pal2`/`pal4`/`pal6`/`pal8`,
    optional bias, optional fused ReLU / 128B LUT, `const_gen`). -/
def execNeConv {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (neConv)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, ene, h7, _) ← decodeHeaderMeta task ctx
  if ene < 1 || ene > 5 then throw s!"trap ({ctx}): invalid ene={ene}"
  let logNE := ene - 1

  let winReg := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let hinReg := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let cin := (← requireWrite task.writes regCin "Cin").value.toNat
  let wout := (← decodeFieldChecked (dim16Layout "Wout") (← requireWrite task.writes regWout "Wout").value "val").toNat
  let hout := (← decodeFieldChecked (dim16Layout "Hout") (← requireWrite task.writes regHout "Hout").value "val").toNat
  let cout := (← requireWrite task.writes regCout "Cout").value.toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat
  if winReg == 0 || hinReg == 0 || cin == 0 || wout == 0 || hout == 0 || cout == 0 || th == 0 then
    throw s!"trap ({ctx}): zero dimension"

  let wConvCfg ← requireWrite task.writes regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wConvCfg.value "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wConvCfg.value "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wConvCfg.value "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wConvCfg.value "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wConvCfg.value "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wConvCfg.value "pt").toNat
  let isDepthwise := (findWrite task.writes regDwGroups).isSome
  if isDepthwise && cin != cout then
    throw s!"trap ({ctx}): depthwise conv cin={cin} != cout={cout}"

  let wNeCommon ← requireWrite task.writes regNeCommon "neCommon"
  let f := (← decodeFieldChecked neCommonLayout wNeCommon.value "F").toNat
  let wNeTile ← requireWrite task.writes regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout wNeTile.value "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat
  let effOcg := if isDepthwise then 0 else ocg

  let wNeCfg ← requireWrite task.writes regNeCfg "neCfg"
  let wKind ← decodeFieldChecked neCfgQuantLayout wNeCfg.value "wKind"
  let wWidth := (← decodeFieldChecked neCfgQuantLayout wNeCfg.value "wWidth").toNat
  let isSparse := (← decodeFieldChecked neCfgQuantLayout wNeCfg.value "sparse") == 1
  let hasZP := (← decodeFieldChecked neCfgQuantLayout wNeCfg.value "hasZP") == 1
  let isFp16 := wKind == wKindFp16
  let isPal := wKind == wKindPal
  let isInt := isIntegerWeightKind wKind

  let wNeOp ← requireWrite task.writes regNeOp "neOp"
  let biasInKernel := (← decodeFieldChecked neOpQuantLayout wNeOp.value "biasInKernel") == 1
  let perLaneScale := (← decodeFieldChecked neOpQuantLayout wNeOp.value "perLaneScale") == 1
  let hasRelu := (← decodeFieldChecked neOpQuantLayout wNeOp.value "relu") == 1
  let hasLut := (← decodeFieldChecked neOpQuantLayout wNeOp.value "lut") == 1

  let wNeScale ← requireWrite task.writes regNeScale "neScale"
  let neScaleBits := (← decodeFieldChecked neScaleExtLayout wNeScale.value "val").toUInt16
  let neScalePexp := (← decodeFieldChecked neScaleExtLayout wNeScale.value "pexp").toNat

  let (sbVal, sbShift) ← match findWrite task.writes regScalarBias with
    | some wSb =>
      let v := (← decodeFieldChecked scalarBiasExtLayout wSb.value "val").toUInt16
      let sh := (← decodeFieldChecked scalarBiasExtLayout wSb.value "biasShift").toNat
      pure (v, sh)
    | none => pure ((0 : UInt16), 0)

  -- Decode port configs & staging sizes
  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let fullH ←
    if !src1Cfg.isL2 && kw == 3 && sx == 2 then
      let (_, tgt, _) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      match tgt with
      | .surface s => pure s.height.toNat
      | _ => pure hinReg
    else pure hinReg
  let fullW ←
    if !src1Cfg.isL2 && kw == 3 && sx == 2 then
      let (_, tgt, _) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      match tgt with
      | .surface s => pure s.width.toNat
      | _ => pure winReg
    else pure winReg

  let src1Row := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
  let srcStageBytes := mConvInRows kw fullH sx pt hout th * src1Row
  let resStageBytes ←
    if resIsL2 then pure 0
    else if direct then pure (((1 : Nat) <<< (f + effOcg + fat)) * 512)
    else
      let rRow := (← requireWrite task.writes regResRowStride "resRowStride").value.toNat
      pure (th * rRow)

  let (srcPort, srcL2Acc, srcDramAcc?) ← decodeSrcPort3D st.info task.writes src1Cfg
    cin fullH fullW srcStageBytes
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    .src1L2 .src1Stage .src1Dma ctx
  let (resPort, resL2Acc, resDramAcc?) ← decodeResPort3D st.info task.writes resIsL2
    cout hout wout resStageBytes ctx

  -- Decode kernel chunks from `__KERN_0`
  let (_, kTarget, kernBaseOff) ← resolveBarPair st.info task.writes regKernelBaseLo regKernelBaseHi "kernelBaseLo" "kernelBaseHi" ctx
  match kTarget with
  | .kernel _ => pure ()
  | _ => throw s!"trap ({ctx}): kernelBaseLo/Hi does not reference __KERN_0"

  let kern := st.mem.kern
  let cinW := if isDepthwise then 1 else cin
  let taps := kh * kw
  let groups := (1 : Nat) <<< f
  let rep := ((1 : Nat) <<< logNE) >>> f
  if rep == 0 || groups * rep > 16 then
    throw s!"trap ({ctx}): invalid chunk replication groups={groups}, rep={rep}"

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if let some da := srcDramAcc? then dramAccs := dramAccs.push da
  if let some da := resDramAcc? then dramAccs := dramAccs.push da

  -- Record all enabled chunk slots in dramAccs and bounds-check them
  let mut slotRanges : Array (Option (Nat × Nat)) := Array.replicate 16 none
  for s in [:16] do
    if let some sw := findWrite task.writes (regChunkSlot s) then
      let en := (← decodeFieldChecked chunkSlotLayout sw.value "enable") == 1
      if en then
        let cOff := (← requireWrite task.writes (regChunkOffset s) s!"chunkOffset[{s}]").value.toNat
        let cSz := (← requireWrite task.writes (regChunkSize s) s!"chunkSize[{s}]").value.toNat
        if cSz == 0 || cSz > aneMaxKernelChunkBytes then
          throw s!"trap ({ctx}): chunk slot {s} size {cSz} invalid"
        if kernBaseOff + cOff + cSz > kern.size then
          throw s!"trap (kernel OOB): {ctx} chunk slot {s} [{kernBaseOff + cOff}, {kernBaseOff + cOff + cSz}) exceeds __KERN_0 size {kern.size}"
        slotRanges := slotRanges.set! s (some (kernBaseOff + cOff, cSz))
        dramAccs := dramAccs.push {
          resource := .kernel, lo := kernBaseOff + cOff, hi := kernBaseOff + cOff + cSz,
          isWrite := false, port := .kernel
        }

  -- Check S1–S5 hazards before writing any memory
  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .neConv
    engine := .ne
    isNeCompute := true
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  -- Unpack weights, biases, scales, and optional fused LUT directly from `__KERN_0`
  let mut weights : Array α := Array.replicate (cout * cinW * taps) AneScalar.zero
  let mut biases : Array α := Array.replicate cout AneScalar.zero
  let mut effScales : Array α := Array.replicate cout AneScalar.one
  let mut lutWords : Array UInt16 := #[]

  let tensorScale : α := AneScalar.ldexp (AneScalar.ofF16 neScaleBits) (-(neScalePexp : Int))
  let isSignedInt := wKind == wKindInt8 || wKind == wKindInt4

  for g in [:groups] do
    let blocks := mGroupBlocks isDepthwise cout f effOcg g
    if !blocks.isEmpty then
      let s := g * rep
      let some (chunkStart, chunkSize) := slotRanges.getD s none
        | throw s!"trap ({ctx}): missing enabled kernel chunk slot {s} for group {g}"
      let chunkEnd := chunkStart + chunkSize
      let mut pos := chunkStart

      if isFp16 then
        if hasLut then
          checkChunkBounds pos aneLutTableBytes chunkEnd s!"fused LUT (slot {s})" ctx
          if lutWords.isEmpty then
            let mut lw : Array UInt16 := Array.mkEmpty 64
            for wi in [:64] do
              lw := lw.push (← readU16LE kern (pos + 2 * wi))
            lutWords := lw
          pos := pos + aneLutTableBytes
        if !isSparse then
          for (o0, n) in blocks do
            if biasInKernel then
              checkChunkBounds pos (2 * n) chunkEnd s!"fp16 bias (slot {s})" ctx
              for k in [:n] do
                let h ← readU16LE kern (pos + 2 * k)
                biases := biases.set! (o0 + k) (AneScalar.ofF16 h)
              pos := pos + 2 * n
            checkChunkBounds pos (2 * cinW * taps * n) chunkEnd s!"fp16 weights (slot {s})" ctx
            for ci in [:cinW] do
              for tp in [:taps] do
                for k in [:n] do
                  let h ← readU16LE kern pos
                  pos := pos + 2
                  weights := weights.set! (((o0 + k) * cinW + ci) * taps + tp) (AneScalar.ofF16 h)
        else
          let chunkSlice := kern.extract chunkStart chunkEnd
          for (o0, n) in blocks do
            if biasInKernel then
              checkChunkBounds pos (2 * n) chunkEnd s!"sparse bias (slot {s})" ctx
              for k in [:n] do
                let h ← readU16LE kern (pos + 2 * k)
                biases := biases.set! (o0 + k) (AneScalar.ofF16 h)
              pos := pos + 2 * n
            if pos >= chunkEnd then
              throw s!"trap (kernel chunk OOB): {ctx} sparse stream starts past chunkEnd {chunkEnd} (slot {s})"
            let (decodedSlots, consumed) ← decodeSparseStream chunkSlice (pos - chunkStart)
            pos := pos + consumed
            let ev := alignUp n 2
            for ci in [:cinW] do
              for slotIdx in [:16] do
                if let some tp := stride2TapSlots[slotIdx]! then
                  for l in [:n] do
                    let flatSlot := (ci * 16 + slotIdx) * ev + l
                    let h := decodedSlots.getD flatSlot 0
                    weights := weights.set! (((o0 + l) * cinW + ci) * 9 + tp) (AneScalar.ofF16 h)
      else if isPal then
        let numEntries := (1 : Nat) <<< wWidth
        let tblBytes := quantTableBytes wKind wWidth
        checkChunkBounds chunkStart (max tblBytes (2 * numEntries)) chunkEnd s!"palette table (slot {s})" ctx
        let mut pal : Array α := Array.mkEmpty numEntries
        for ei in [:numEntries] do
          let h ← readU16LE kern (chunkStart + 2 * ei)
          pal := pal.push (AneScalar.ofF16 h)
        pos := chunkStart + tblBytes
        for (o0, n) in blocks do
          if biasInKernel then
            checkChunkBounds pos (2 * n) chunkEnd s!"pal bias (slot {s})" ctx
            for k in [:n] do
              let h ← readU16LE kern (pos + 2 * k)
              biases := biases.set! (o0 + k) (AneScalar.ofF16 h)
            pos := pos + 2 * n
          let numCodes := cinW * taps * n
          let packedBytes := packedByteCount wWidth numCodes
          checkChunkBounds pos packedBytes chunkEnd s!"pal packed codes (slot {s})" ctx
          let packedSlice := kern.extract pos (pos + packedBytes)
          pos := pos + packedBytes
          let codes := unpackBitsLSB wWidth packedSlice numCodes
          for idx in [:numCodes] do
            let k := idx % n
            let rem := idx / n
            let tp := rem % taps
            let ci := rem / taps
            let cVal := codes[idx]!.toNat
            weights := weights.set! (((o0 + k) * cinW + ci) * taps + tp) (pal.getD cVal AneScalar.zero)
      else if isInt then
        let hasDecodeTbl := wKind == wKindInt4 || wKind == wKindUint4
        let tblBytes := quantTableBytes wKind wWidth
        checkChunkBounds chunkStart (max tblBytes (if hasDecodeTbl then 16 else 0)) chunkEnd s!"quant decode table (slot {s})" ctx
        let mut decodeTbl : Array UInt8 := #[]
        if hasDecodeTbl then
          for ti in [:16] do
            decodeTbl := decodeTbl.push (← readU8 kern (chunkStart + ti))
        pos := chunkStart + tblBytes
        for (o0, n) in blocks do
          if perLaneScale then
            checkChunkBounds pos (2 * n) chunkEnd s!"per-lane scales (slot {s})" ctx
            for k in [:n] do
              let h ← readU16LE kern (pos + 2 * k)
              effScales := effScales.set! (o0 + k) (AneScalar.ldexp (AneScalar.ofF16 h) (-(neScalePexp : Int)))
            pos := pos + 2 * n
          else
            for k in [:n] do
              effScales := effScales.set! (o0 + k) tensorScale
          if biasInKernel then
            checkChunkBounds pos (2 * n) chunkEnd s!"int bias (slot {s})" ctx
            for k in [:n] do
              let h ← readU16LE kern (pos + 2 * k)
              biases := biases.set! (o0 + k) (AneScalar.ofF16 h)
            pos := pos + 2 * n
          let mut zps : Array Int := Array.replicate n 0
          if hasZP then
            checkChunkBounds pos n chunkEnd s!"int zero-points (slot {s})" ctx
            for k in [:n] do
              let zb ← readU8 kern (pos + k)
              zps := zps.set! k (if isSignedInt then s8ToInt zb else (zb.toNat : Int))
            pos := pos + n
          let numCodes := cinW * taps * n
          let packedBytes := packedByteCount wWidth numCodes
          checkChunkBounds pos packedBytes chunkEnd s!"int packed codes (slot {s})" ctx
          let packedSlice := kern.extract pos (pos + packedBytes)
          pos := pos + packedBytes
          let codes := unpackBitsLSB wWidth packedSlice numCodes
          for idx in [:numCodes] do
            let k := idx % n
            let rem := idx / n
            let tp := rem % taps
            let ci := rem / taps
            let rawCode := codes[idx]!
            let qByte := if hasDecodeTbl then decodeTbl.getD rawCode.toNat 0 else rawCode
            let qInt : Int := if isSignedInt then s8ToInt qByte else (qByte.toNat : Int)
            let wInt : Int := qInt - zps[k]!
            weights := weights.set! (((o0 + k) * cinW + ci) * taps + tp) (AneScalar.ofInt wInt)
      else
        throw s!"trap ({ctx}): unsupported wKind={wKind}"

  if isFp16 && !biasInKernel && !isDepthwise && cout == 1 then
    biases := biases.set! 0 (AneScalar.ofF16 sbVal)
  else if isPal && !biasInKernel && cout == 1 && sbVal != 0 then
    biases := biases.set! 0 (AneScalar.ofF16 sbVal)

  -- Execute convolution & write output elements
  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0

  for oc in [:cout] do
    let bVal := biases.getD oc AneScalar.zero
    let scVal := effScales.getD oc AneScalar.one
    for oy in [:hout] do
      for ox in [:wout] do
        let mut acc : α := AneScalar.zero
        if isDepthwise then
          let wBase := oc * taps
          for ky in [:kh] do
            let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
            if iyInt >= 0 && iyInt < (hinReg : Int) then
              let iy := iyInt.toNat
              for kx in [:kw] do
                let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
                if ixInt >= 0 && ixInt < (winReg : Int) then
                  let ix := ixInt.toNat
                  let xv ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 oc iy ix)
                  let wv := weights.getD (wBase + ky * kw + kx) AneScalar.zero
                  acc := AneScalar.add acc (AneScalar.mul xv wv)
        else
          for ci in [:cin] do
            let wBase := (oc * cin + ci) * taps
            for ky in [:kh] do
              let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
              if iyInt >= 0 && iyInt < (hinReg : Int) then
                let iy := iyInt.toNat
                for kx in [:kw] do
                  let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
                  if ixInt >= 0 && ixInt < (winReg : Int) then
                    let ix := ixInt.toNat
                    let xv ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ci iy ix)
                    let wv := weights.getD (wBase + ky * kw + kx) AneScalar.zero
                    acc := AneScalar.add acc (AneScalar.mul xv wv)
        let preAct : α :=
          if isInt then
            let withBias :=
              if biasInKernel then AneScalar.add acc (AneScalar.ldexp bVal (sbShift : Int))
              else acc
            let scaled := AneScalar.mul withBias scVal
            if !biasInKernel && cout == 1 && sbVal != 0 then
              AneScalar.add scaled (AneScalar.ofF16 sbVal)
            else scaled
          else
            AneScalar.add acc bVal
        let outVal : α :=
          if hasLut then
            AneScalar.evalLut lutWords neScaleBits none preAct
          else if hasRelu then
            AneScalar.roundOut (AneScalar.relu preAct)
          else
            AneScalar.roundOut preAct
        dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 oc oy ox) outVal resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      neConvTasks := st.stats.neConvTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 2: Standalone NE Activation (`relu`, `copy`, and all 23 128-byte LUT activations). -/
def execNeAct {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (neAct)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx
  let w := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let c := (← requireWrite task.writes regCin "Cin").value.toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat

  let wNeCommon ← requireWrite task.writes regNeCommon "neCommon"
  let f := (← decodeFieldChecked neCommonLayout wNeCommon.value "F").toNat
  let wNeTile ← requireWrite task.writes regNeTile "neTile"
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat

  let wNeOp ← requireWrite task.writes regNeOp "neOp"
  let noShift := (← decodeFieldChecked neActOpLayout wNeOp.value "noShift") == 1
  let isRelu := (← decodeFieldChecked neActOpLayout wNeOp.value "relu") == 1
  let isLut := (← decodeFieldChecked neActOpLayout wNeOp.value "lut") == 1
  let preScaleBits := (← decodeFieldChecked neScaleLayout (← requireWrite task.writes regNeScale "neScale").value "val").toUInt16
  let shiftBits? : Option UInt16 ←
    if noShift then pure none
    else
      let sb := (← decodeFieldChecked scalarBiasLayout (← requireWrite task.writes regScalarBias "scalarBias").value "val").toUInt16
      pure (some sb)

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let src1Row := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
  let resStageBytes ←
    if resIsL2 then pure 0
    else if direct then pure (((1 : Nat) <<< (f + fat)) * 512)
    else pure (th * (← requireWrite task.writes regResRowStride "resRowStride").value.toNat)

  let (srcPort, srcL2Acc, srcDramAcc?) ← decodeSrcPort3D st.info task.writes src1Cfg
    c h w (th * src1Row)
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    .src1L2 .src1Stage .src1Dma ctx
  let (resPort, resL2Acc, resDramAcc?) ← decodeResPort3D st.info task.writes resIsL2
    c h w resStageBytes ctx

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if let some da := srcDramAcc? then dramAccs := dramAccs.push da
  if let some da := resDramAcc? then dramAccs := dramAccs.push da

  let mut lutWords : Array UInt16 := #[]
  if isLut then
    let (_, lutTgt, lutOff) ← resolveBarPair st.info task.writes regLutBaseLo regLutBaseHi "lutBaseLo" "lutBaseHi" ctx
    match lutTgt with
    | .kernel _ => pure ()
    | _ => throw s!"trap ({ctx}): lutBaseLo/Hi does not reference __KERN_0"
    if lutOff + aneLutTableBytes > st.mem.kern.size then
      throw s!"trap (LUT OOB): {ctx} LUT [{lutOff}, {lutOff + aneLutTableBytes}) exceeds __KERN_0 size {st.mem.kern.size}"
    for wi in [:64] do
      lutWords := lutWords.push (← readU16LE st.mem.kern (lutOff + 2 * wi))
    dramAccs := dramAccs.push { resource := .kernel, lo := lutOff, hi := lutOff + aneLutTableBytes, isWrite := false, port := .lut }

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .neAct
    engine := .ne
    isNeCompute := isLut
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for ch in [:c] do
    for y in [:h] do
      for x in [:w] do
        let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch y x)
        let outVal : α :=
          if isLut then AneScalar.evalLut lutWords preScaleBits shiftBits? v
          else if isRelu then AneScalar.roundOut (AneScalar.relu v)
          else v
        dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch y x) outVal resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      neActTasks := st.stats.neActTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 3: Dynamic Runtime-Kernel Batched NE MatMul (`Y[b, m, n] = scale * sum_k A[b, m, k] * B[b, k, n]`). -/
def execNeMatmul {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (neMatmul)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, extProd?) ← decodeHeaderMeta task ctx

  let n := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let k := (← requireWrite task.writes regCin "Cin").value.toNat
  let m := (← requireWrite task.writes regCout "Cout").value.toNat
  let b ← match findWrite task.writes regBatchN with
    | some wb => pure (← decodeFieldChecked (dim16Layout "BatchN") wb.value "val").toNat
    | none => pure 1
  if b == 0 || m == 0 || k == 0 || n == 0 || m > 16 then
    throw s!"trap ({ctx}): invalid matmul dims (B={b}, M={m}, K={k}, N={n})"

  let wNeCommon ← requireWrite task.writes regNeCommon "neCommon"
  let f := (← decodeFieldChecked neMatmulCommonLayout wNeCommon.value "F").toNat
  let scaleBits := (← decodeFieldChecked neScaleLayout (← requireWrite task.writes regNeScale "neScale").value "val").toUInt16
  let scaleVal : α := AneScalar.ofF16 scaleBits

  -- Resolve runtime kernel A (`[B, M, 1, K]` in input surface or BAR 3 scratch)
  let (_, kTarget, kOff) ← resolveBarPair st.info task.writes regKernelBaseLo regKernelBaseHi "kernelBaseLo" "kernelBaseHi" ctx
  let (kReg, kRes, kCap) ← barTargetToMemRegion st.info kTarget true false ctx
  if kOff % aneDmaLineBytes != 0 then
    throw s!"trap (matmul kernel alignment): {ctx} kernelBase {toHex kOff} is not 64B-aligned"
  let chunkSize := alignUp (2 * k) aneDmaLineBytes
  if chunkSize == 0 || chunkSize > aneMaxKernelChunkBytes then
    throw s!"trap ({ctx}): chunkSize {chunkSize} invalid"
  let kBatchSt := match findWrite task.writes regKernelBatchStride with
    | some wbs => wbs.value.toNat
    | none => m * chunkSize
  if kBatchSt % aneDmaLineBytes != 0 then
    throw s!"trap (matmul kernel alignment): {ctx} kernelBatchStride {kBatchSt} is not 64B-aligned"
  if b > 1 && kBatchSt < m * chunkSize then
    throw s!"trap (matmul kernel stride): {ctx} kernelBatchStride {kBatchSt} < M*chunkSize ({m * chunkSize})"

  let mut chunkOffs : Array Nat := Array.mkEmpty m
  for s in [:m] do
    let wSlot ← requireWrite task.writes (regChunkSlot s) s!"chunkSlot[{s}]"
    let slotEn ← decodeFieldChecked chunkSlotDynLayout wSlot.value "enable"
    if slotEn != 1 then
      throw s!"trap (matmul chunk slot): {ctx} active chunkSlot[{s}] must set enable=1"
    let cOff := (← requireWrite task.writes (regChunkOffset s) s!"chunkOffset[{s}]").value.toNat
    let cSz := (← requireWrite task.writes (regChunkSize s) s!"chunkSize[{s}]").value.toNat
    if cOff != s * chunkSize || cOff + chunkSize > m * chunkSize then
      throw s!"trap (matmul chunk offset): {ctx} chunkOffset[{s}]={cOff} != expected {s * chunkSize}"
    if cSz != chunkSize then
      throw s!"trap ({ctx}): chunkSize[{s}]={cSz} != {chunkSize}"
    chunkOffs := chunkOffs.push cOff

  let kEnd := kOff + (if b > 1 then (b - 1) * kBatchSt else 0) + m * chunkSize
  if kEnd > kCap then
    throw s!"trap (matmul kernel OOB): {ctx} [{toHex kOff}, {toHex kEnd}) exceeds {kReg.label} capacity {kCap}"

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if b > 1 && kBatchSt > m * chunkSize then
    for bIdx in [:b] do
      let lo := kOff + bIdx * kBatchSt
      dramAccs := dramAccs.push { resource := kRes, lo := lo, hi := lo + m * chunkSize, isWrite := false, port := .kernel }
  else
    dramAccs := dramAccs.push { resource := kRes, lo := kOff, hi := kOff + b * m * chunkSize, isWrite := false, port := .kernel }

  -- Decode src1 (B in `[B, K, 1, N]`) and res (Y in `[B, M, 1, N]`)
  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let rowBN := alignUp (2 * n) aneDmaLineBytes
  let srcBaseL2 := (← requireWrite task.writes regSrc1Base "src1Base").value.toNat
  let (srcPort, srcL2Acc) ←
    if src1Cfg.isL2 then
      let srcChsL2 ← match findWrite task.writes regSrc1ChanStride with
        | some wc => pure wc.value.toNat
        | none =>
          if k == 1 then pure (2 * alignUp n 8)
          else throw s!"trap ({ctx}): missing src1ChanStride for L2 K={k} > 1"
      let l2NSt := match findWrite task.writes regSrc1RowBytesB with | some w => w.value.toNat | none => k * srcChsL2
      let l2Bytes := alignUp (b * k * srcChsL2) aneDmaLineBytes
      let pd : PortDesc := { region := .l2, isL2 := true, baseOff := srcBaseL2, rowStride := 0, planeStride := srcChsL2, nStride := l2NSt }
      pure (pd, { lo := srcBaseL2, hi := srcBaseL2 + l2Bytes, isWrite := false, role := .src1L2 })
    else
      let srcChsL2 := (← requireWrite task.writes regSrc1ChanStride "src1ChanStride").value.toNat
      let srcRowL2 := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
      if srcRowL2 < k * srcChsL2 then
        throw s!"trap (matmul src1 L2 stride): {ctx} src1RowStride {srcRowL2} < K*src1ChanStride ({k * srcChsL2})"
      let (_, tgt, off) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      let (reg, resId, cap) ← barTargetToMemRegion st.info tgt true false ctx
      if off % aneDmaLineBytes != 0 then
        throw s!"trap (matmul src1 alignment): {ctx} base offset {toHex off} is not 64B-aligned"
      let pSt ← match findWrite task.writes regSrc1DmaPlaneStride with
        | some wp =>
          let ps := wp.value.toNat
          if ps < rowBN || ps % aneDmaLineBytes != 0 then
            throw s!"trap (matmul src1 stride): {ctx} src1DmaPlaneStride {ps} must be >= {rowBN} and 64B-aligned"
          pure ps
        | none =>
          if k > 1 then throw s!"trap (matmul src1 stride): {ctx} missing src1DmaPlaneStride for K={k} > 1"
          pure rowBN
      let nSt ← match findWrite task.writes regSrc1DmaNStride with
        | some wn =>
          let ns := wn.value.toNat
          if ns < k * pSt || ns % aneDmaLineBytes != 0 then
            throw s!"trap (matmul src1 stride): {ctx} src1DmaNStride {ns} must be >= K*planeStride ({k * pSt}) and 64B-aligned"
          pure ns
        | none =>
          if b > 1 then throw s!"trap (matmul src1 stride): {ctx} missing src1DmaNStride for B={b} > 1"
          pure (k * pSt)
      let inExt := (b - 1) * nSt + (k - 1) * pSt + rowBN
      if off + inExt > cap then
        throw s!"trap (matmul src1 OOB): {ctx} [{toHex off}, {toHex (off + inExt)}) exceeds {reg.label} capacity {cap}"
      dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + inExt, isWrite := false, port := .src1Dma }
      let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := 0, planeStride := pSt, nStride := nSt }
      pure (pd, { lo := srcBaseL2, hi := srcBaseL2 + srcRowL2, isWrite := true, role := .src1Stage })

  let resBaseL2 := (← requireWrite task.writes regResBase "resBase").value.toNat
  let (resPort, resL2Acc) ←
    if resIsL2 then
      let resChsL2 ← match findWrite task.writes regResChanStride with
        | some wc => pure wc.value.toNat
        | none =>
          if m == 1 then pure (2 * alignUp n 8)
          else throw s!"trap ({ctx}): missing resChanStride for L2 M={m} > 1"
      let l2NSt := match findWrite task.writes regResRowBytesB with | some w => w.value.toNat | none => m * resChsL2
      let l2Bytes := alignUp (b * m * resChsL2) aneDmaLineBytes
      let pd : PortDesc := { region := .l2, isL2 := true, baseOff := resBaseL2, rowStride := 0, planeStride := resChsL2, nStride := l2NSt }
      pure (pd, { lo := resBaseL2, hi := resBaseL2 + l2Bytes, isWrite := true, role := .resL2 })
    else
      let (_, tgt, off) ← resolveBarPair st.info task.writes regResBaseLo regResBaseHi "resBaseLo" "resBaseHi" ctx
      let (reg, resId, cap) ← barTargetToMemRegion st.info tgt false true ctx
      if off % aneDmaLineBytes != 0 then
        throw s!"trap (matmul res alignment): {ctx} base offset {toHex off} is not 64B-aligned"
      let pSt ← match findWrite task.writes regResDmaPlaneStride with
        | some wp =>
          let ps := wp.value.toNat
          if ps < rowBN || ps % aneDmaLineBytes != 0 then
            throw s!"trap (matmul res stride): {ctx} resDmaPlaneStride {ps} must be >= {rowBN} and 64B-aligned"
          pure ps
        | none =>
          if m > 1 then throw s!"trap (matmul res stride): {ctx} missing resDmaPlaneStride for M={m} > 1"
          pure rowBN
      let nSt ← match findWrite task.writes regResDmaNStride with
        | some wn =>
          let ns := wn.value.toNat
          if ns < m * pSt || ns % rowBN != 0 then
            throw s!"trap (matmul res stride): {ctx} resDmaNStride {ns} must be >= M*planeStride ({m * pSt}) and a multiple of {rowBN}"
          pure ns
        | none =>
          if b > 1 then throw s!"trap (matmul res stride): {ctx} missing resDmaNStride for B={b} > 1"
          pure (m * pSt)
      let outExt := (if b > 1 then (b - 1) * nSt else 0) + (m - 1) * pSt + rowBN
      if off + outExt > cap then
        throw s!"trap (matmul res OOB): {ctx} [{toHex off}, {toHex (off + outExt)}) exceeds {reg.label} capacity {cap}"
      if b > 1 && pSt == rowBN && nSt > m * rowBN then
        for bIdx in [:b] do
          let lo := off + bIdx * nSt
          let hi := lo + m * rowBN
          dramAccs := dramAccs.push { resource := resId, lo := lo, hi := hi, isWrite := true, port := .resDma, coverage := .dense lo hi }
      else
        let cov := classifyStridedWriteCoverage b 1 m 1 n off nSt 0 pSt rowBN
        dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + outExt, isWrite := true, port := .resDma, coverage := cov }
      let stageSz ←
        if direct then pure (((1 : Nat) <<< f) * 512)
        else
          let resChsL2 := (← requireWrite task.writes regResChanStride "resChanStride").value.toNat
          let resRowL2 := (← requireWrite task.writes regResRowStride "resRowStride").value.toNat
          if resRowL2 < m * resChsL2 then
            throw s!"trap (matmul res L2 stride): {ctx} resRowStride {resRowL2} < M*resChanStride ({m * resChsL2})"
          pure resRowL2
      let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := 0, planeStride := pSt, nStride := nSt }
      pure (pd, { lo := resBaseL2, hi := resBaseL2 + stageSz, isWrite := true, role := .resStage })

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .neMatmul
    engine := .ne
    isNeCompute := true
    isMultiBatch := b > 1
    liveL2Mask := h7
    extProducerTask := extProd?
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for bIdx in [:b] do
    let aBatchOff := kOff + bIdx * kBatchSt
    for mIdx in [:m] do
      let aRowOff := aBatchOff + chunkOffs[mIdx]!
      for nIdx in [:n] do
        let mut acc : α := AneScalar.zero
        for kIdx in [:k] do
          let av ← readRegionElem srcMem kReg (aRowOff + 2 * kIdx)
          let bv ← readRegionElem srcMem srcPort.region (srcPort.byteOffset bIdx 0 kIdx 0 nIdx)
          acc := AneScalar.add acc (AneScalar.mul av bv)
        let outVal := AneScalar.roundOut (AneScalar.mul acc scaleVal)
        dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset bIdx 0 mIdx 0 nIdx) outVal resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      neMatmulTasks := st.stats.neMatmulTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 4: DMA View (5D strided copy, T-mode `C <-> W` transpose, L2-assisted `w_slice`/`w_stitch`/`pack_out`). -/
def execNeView {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (neView)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx

  let w := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let c := (← requireWrite task.writes regCin "Cin").value.toNat
  let d ← match findWrite task.writes regDin with
    | some wd => pure (← decodeFieldChecked (dim16Layout "Din") wd.value "val").toNat
    | none => pure 1
  let batchN ← match findWrite task.writes regBatchN with
    | some wn => pure (← decodeFieldChecked (dim16Layout "BatchN") wn.value "val").toNat
    | none => pure 1
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat
  if w == 0 || h == 0 || c == 0 || d == 0 || batchN == 0 || th == 0 then
    throw s!"trap ({ctx}): zero dimension"

  let wNeCommon ← requireWrite task.writes regNeCommon "neCommon"
  let f := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "F").toNat
  let transposeCW := (← decodeFieldChecked neViewCommonLayout wNeCommon.value "transposeOut") == 1
  let wNeTile ← requireWrite task.writes regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout wNeTile.value "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let mut dramAccs : Array VerifiedDramAccess := #[]
  let srcBaseL2 := (← requireWrite task.writes regSrc1Base "src1Base").value.toNat
  let srcChsL2 := (← requireWrite task.writes regSrc1ChanStride "src1ChanStride").value.toNat
  let srcRowL2 := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat

  let (srcPort, srcL2Acc) ←
    if src1Cfg.isL2 then
      let l2Bytes := alignUp (h * srcRowL2) aneDmaLineBytes
      let pd : PortDesc := { region := .l2, isL2 := true, baseOff := srcBaseL2, rowStride := srcRowL2, planeStride := srcChsL2 }
      pure (pd, { lo := srcBaseL2, hi := srcBaseL2 + l2Bytes, isWrite := false, role := .src1L2 })
    else
      let (_, tgt, off) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      let (reg, resId, cap) ← barTargetToMemRegion st.info tgt true false ctx
      if off % aneDmaLineBytes != 0 then
        throw s!"trap (view src alignment): {ctx} base offset {toHex off} is not 64B-aligned"
      let rSt := match findWrite task.writes regSrc1DmaRowStride with | some wr => wr.value.toNat | none => 0
      let pSt := match findWrite task.writes regSrc1DmaPlaneStride with | some wr => wr.value.toNat | none => 0
      let dSt := match findWrite task.writes regSrc1DmaDStride with | some wr => wr.value.toNat | none => 0
      let nSt := match findWrite task.writes regSrc1DmaNStride with | some wr => wr.value.toNat | none => 0
      if rSt % aneDmaLineBytes != 0 || pSt % aneDmaLineBytes != 0 || dSt % aneDmaLineBytes != 0 || nSt % aneDmaLineBytes != 0 then
        throw s!"trap (view src alignment): {ctx} strides ({rSt}, {pSt}, {dSt}, {nSt}) not 64B-aligned"
      let rawExt := 2 * w + (h - 1) * rSt + (c - 1) * pSt + (d - 1) * dSt + (batchN - 1) * nSt
      let alignedEnd := alignUp (off + rawExt) aneDmaLineBytes
      if alignedEnd > cap then
        throw s!"trap (view src OOB): {ctx} [{toHex off}, {toHex alignedEnd}) exceeds {reg.label} capacity {cap}"
      dramAccs := dramAccs.push { resource := resId, lo := off, hi := alignedEnd, isWrite := false, port := .src1Dma }
      let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := rSt, planeStride := pSt, dStride := dSt, nStride := nSt }
      pure (pd, { lo := srcBaseL2, hi := srcBaseL2 + th * srcRowL2, isWrite := true, role := .src1Stage })

  let resBaseL2 := (← requireWrite task.writes regResBase "resBase").value.toNat
  let (resPort, resL2Acc) ←
    if resIsL2 then
      let resChsL2 := (← requireWrite task.writes regResChanStride "resChanStride").value.toNat
      let resRowL2 := (← requireWrite task.writes regResRowStride "resRowStride").value.toNat
      let l2Bytes := alignUp (h * resRowL2) aneDmaLineBytes
      let pd : PortDesc := { region := .l2, isL2 := true, baseOff := resBaseL2, rowStride := resRowL2, planeStride := resChsL2 }
      pure (pd, { lo := resBaseL2, hi := resBaseL2 + l2Bytes, isWrite := true, role := .resL2 })
    else
      let (_, tgt, off) ← resolveBarPair st.info task.writes regResBaseLo regResBaseHi "resBaseLo" "resBaseHi" ctx
      let (reg, resId, cap) ← barTargetToMemRegion st.info tgt false true ctx
      if off % aneDmaLineBytes != 0 then
        throw s!"trap (view res alignment): {ctx} base offset {toHex off} is not 64B-aligned"
      let rSt := match findWrite task.writes regResDmaRowStride with | some wr => wr.value.toNat | none => 0
      let pSt := match findWrite task.writes regResDmaPlaneStride with | some wr => wr.value.toNat | none => 0
      let dSt := match findWrite task.writes regResDmaDStride with | some wr => wr.value.toNat | none => 0
      let nSt := match findWrite task.writes regResDmaNStride with | some wr => wr.value.toNat | none => 0
      if rSt % aneDmaLineBytes != 0 || pSt % aneDmaLineBytes != 0 || dSt % aneDmaLineBytes != 0 || nSt % aneDmaLineBytes != 0 then
        throw s!"trap (view res alignment): {ctx} strides ({rSt}, {pSt}, {dSt}, {nSt}) not 64B-aligned"
      -- Kernel ane_hx_dma_tile destination bound (evaluates using Wout=w, Cout=c even in T-mode)
      let rawKernelOutExt := 2 * w + (h - 1) * rSt + (c - 1) * pSt + (d - 1) * dSt + (batchN - 1) * nSt
      let alignedKernelOutEnd := alignUp (off + rawKernelOutExt) aneDmaLineBytes
      if alignedKernelOutEnd > cap then
        throw s!"trap (view res kernel OOB): {ctx} ane_hx_dma_tile bound [{toHex off}, {toHex alignedKernelOutEnd}) exceeds {reg.label} capacity {cap}"
      let (rw, rch) := if transposeCW then (c, w) else (w, c)
      let rawActual := 2 * rw + (h - 1) * rSt + (rch - 1) * pSt + (d - 1) * dSt + (batchN - 1) * nSt
      let alignedEnd := alignUp (off + rawActual) aneDmaLineBytes
      if alignedEnd > cap then
        throw s!"trap (view res OOB): {ctx} [{toHex off}, {toHex alignedEnd}) exceeds {reg.label} capacity {cap}"
      let cov := classifyStridedWriteCoverage batchN d rch h rw off nSt dSt pSt rSt
      dramAccs := dramAccs.push { resource := resId, lo := off, hi := alignedEnd, isWrite := true, port := .resDma, coverage := cov }
      let stageSz ←
        if direct then pure (((1 : Nat) <<< (f + ocg + fat)) * 512)
        else pure (th * (← requireWrite task.writes regResRowStride "resRowStride").value.toNat)
      let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := rSt, planeStride := pSt, dStride := dSt, nStride := nSt }
      pure (pd, { lo := resBaseL2, hi := resBaseL2 + stageSz, isWrite := true, role := .resStage })

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .neView
    engine := .ne
    isNeCompute := false
    isMultiBatch := batchN > 1
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for ni in [:batchN] do
    for di in [:d] do
      for ci in [:c] do
        for yi in [:h] do
          for xi in [:w] do
            let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset ni di ci yi xi)
            let dstOff :=
              if transposeCW then resPort.byteOffset ni di xi yi ci
              else resPort.byteOffset ni di ci yi xi
            dstBuf ← writeElemChecked dstBuf dstCap dstOff v resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      neViewTasks := st.stats.neViewTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 5a: Planar Engine Unary, Chain, and 2-Source Broadcast Binary Ops. -/
def execPeOp {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (peOp)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx

  let outW := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let outH := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let outC := (← requireWrite task.writes regCin "Cin").value.toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat
  let peMode ← decodeFieldChecked peCommonLayout (← requireWrite task.writes regPeCommon "peCommon").value "mode"
  let twoSource := peMode == peCommonTwoSrcValue
  let k := (← decodeFieldChecked peTileLayout (← requireWrite task.writes regPeTile "peTile").value "k").toNat
  let stripW := (1 : Nat) <<< k

  let (b1C, b1H, b1W, b2C, b2H, b2W) ←
    if twoSource then
      let bWord := match findWrite task.writes regPeBcast with | some w => w.value | none => 0
      let f1W := (← decodeFieldChecked peBcastLayout bWord "src1W") == 1
      let f1H := (← decodeFieldChecked peBcastLayout bWord "src1H") == 1
      let f1C := (← decodeFieldChecked peBcastLayout bWord "src1C") == 1
      let f2W := (← decodeFieldChecked peBcastLayout bWord "src2W") == 1
      let f2H := (← decodeFieldChecked peBcastLayout bWord "src2H") == 1
      let f2C := (← decodeFieldChecked peBcastLayout bWord "src2C") == 1
      pure (f1C, f1H, f1W, f2C, f2H, f2W)
    else
      pure (false, false, false, false, false, false)

  let s1C := if b1C then 1 else outC
  let s1H := if b1H then 1 else outH
  let s1W := if b1W then 1 else outW
  let s2C := if b2C then 1 else outC
  let s2H := if b2H then 1 else outH
  let s2W := if b2W then 1 else outW

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let src2Cfg? ←
    if twoSource then some <$> decodeSrcCfg "src2Cfg" (← requireWrite task.writes regSrc2Cfg "src2Cfg").value isFirst hasPriorNe hasPriorPe ctx
    else pure none
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"
  let (src2DepKind, src2DepDist) ←
    if twoSource then decodeSrcDepFields task.writes regSrc2Dep "src2Dep" else pure (0, 0)

  let src1Row := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
  let sz1 := (if s1H > 1 then th else 1) * src1Row
  let (src1Port, src1L2Acc, src1DramAcc?) ← decodeSrcPort3D st.info task.writes src1Cfg
    s1C s1H s1W sz1
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    .src1L2 .src1Stage .src1Dma ctx

  let mut l2Accs : Array VerifiedL2Access := #[src1L2Acc]
  let mut dramAccs : Array VerifiedDramAccess := #[]
  if let some da := src1DramAcc? then dramAccs := dramAccs.push da

  let src2Port? ←
    match src2Cfg? with
    | none => pure none
    | some s2Cfg =>
      let src2Row := (← requireWrite task.writes regSrc2RowStride "src2RowStride").value.toNat
      let sz2 := (if s2H > 1 then th else 1) * src2Row
      let (p2, l2a2, da2?) ← decodeSrcPort3D st.info task.writes s2Cfg
        s2C s2H s2W sz2
        regSrc2Base regSrc2ChanStride regSrc2RowStride
        regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
        .src2L2 .src2Stage .src2Dma ctx
      l2Accs := l2Accs.push l2a2
      if let some da := da2? then dramAccs := dramAccs.push da
      pure (some p2)

  let drow := 2 * min (alignUp outW 8) (max stripW 32)
  let resStageBytes ←
    if resIsL2 then pure 0
    else if direct then pure (mPeDirectResBytes outC drow th)
    else pure (th * (← requireWrite task.writes regResRowStride "resRowStride").value.toNat)
  let (resPort, resL2Acc, resDramAcc?) ← decodeResPort3D st.info task.writes resIsL2
    outC outH outW resStageBytes ctx
  l2Accs := l2Accs.push resL2Acc
  if let some da := resDramAcc? then dramAccs := dramAccs.push da

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .peOp
    engine := .pe
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := l2Accs
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src2WaitNe5 := match src2Cfg? with | some c => c.waitNe5 | none => false
      src2WaitPe22 := match src2Cfg? with | some c => c.waitPe22 | none => false
      src2HandoffNe := match src2Cfg? with | some c => c.handoffNe | none => false
      src2HandoffPe := match src2Cfg? with | some c => c.handoffPe | none => false
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      src2DepKind := src2DepKind
      src2DepDist := src2DepDist
      hasSrc1Dma := !src1Cfg.isL2
      hasSrc2Dma := match src2Cfg? with | some c => !c.isL2 | none => false
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let peOpVal? := (findWrite task.writes regPeOp).map (·.value)
  let inScale? : Option α := (findWrite task.writes regPeInScale).map (fun w => AneScalar.ofF32 w.value)
  let bias? : Option α := (findWrite task.writes regPeBias).map (fun w => AneScalar.ofF32 w.value)
  let scale? : Option α := (findWrite task.writes regPeScale).map (fun w => AneScalar.ofF32 w.value)

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0

  if twoSource then
    let some p2 := src2Port? | throw s!"trap ({ctx}): missing src2 port"
    let some opWord := peOpVal? | throw s!"trap ({ctx}): missing 2-source peOp"
    for ch in [:outC] do
      let c1 := if b1C then 0 else ch
      let c2 := if b2C then 0 else ch
      for y in [:outH] do
        let y1 := if b1H then 0 else y
        let y2 := if b2H then 0 else y
        for x in [:outW] do
          let x1 := if b1W then 0 else x
          let x2 := if b2W then 0 else x
          let a ← readRegionElem srcMem src1Port.region (src1Port.byteOffset 0 0 c1 y1 x1)
          let b ← readRegionElem srcMem p2.region (p2.byteOffset 0 0 c2 y2 x2)
          let raw ←
            if opWord == peOpAddValue then pure (AneScalar.add a b)
            else if opWord == peOpSubValue then pure (AneScalar.sub a b)
            else if opWord == peOpMulValue then pure (AneScalar.mul a b)
            else if opWord == peOpMaxValue then pure (AneScalar.max a b)
            else if opWord == peOpMinValue then pure (AneScalar.min a b)
            else throw s!"trap ({ctx}): unknown 2-source peOp {toHex opWord.toNat}"
          dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch y x) (AneScalar.roundOut raw) resPort.region.label
  else
    for ch in [:outC] do
      for y in [:outH] do
        for x in [:outW] do
          let v ← readRegionElem srcMem src1Port.region (src1Port.byteOffset 0 0 ch y x)
          let outVal ← match peOpVal? with
            | some opWord =>
              if opWord == peOpAbsValue then pure (AneScalar.roundOut (AneScalar.abs v))
              else if opWord == peOpSquareValue then pure (AneScalar.roundOut (AneScalar.mul v v))
              else throw s!"trap ({ctx}): unknown 1-source peOp {toHex opWord.toNat}"
            | none =>
              -- Match H17 PE chain RNA16Step rounding per active stage (`inScale` -> `bias` -> `scale`)
              let mut t := v
              if let some s := inScale? then
                t := AneScalar.roundOut (AneScalar.mul t s)
              if let some b := bias? then
                t := AneScalar.roundOut (AneScalar.add t b)
              if let some s := scale? then
                t := AneScalar.roundOut (AneScalar.mul t s)
              pure (AneScalar.roundOut t)
          dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch y x) outVal resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      peOpTasks := st.stats.peOpTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 5b: Planar Engine 2D Window Pooling (`max`, `avg` with `excludePad`). -/
def execPePool {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (pePool)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx

  let usedW := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let usedH := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let c := (← requireWrite task.writes regCin "Cin").value.toNat
  let outW := (← decodeFieldChecked (dim16Layout "Wout") (← requireWrite task.writes regWout "Wout").value "val").toNat
  let outH := (← decodeFieldChecked (dim16Layout "Hout") (← requireWrite task.writes regHout "Hout").value "val").toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat

  let wConvCfg ← requireWrite task.writes regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wConvCfg.value "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wConvCfg.value "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wConvCfg.value "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wConvCfg.value "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wConvCfg.value "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wConvCfg.value "pt").toNat

  let k := (← decodeFieldChecked peTileLayout (← requireWrite task.writes regPeTile "peTile").value "k").toNat
  let stripW := (1 : Nat) <<< k
  let peOpVal : UInt32 := match findWrite task.writes regPeOp with
    | some wr => wr.value
    | none => 0

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let (fullH, fullW) ←
    if src1Cfg.isL2 then pure (usedH, usedW)
    else
      let (_, tgt, _) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      match tgt with
      | .surface s => pure (s.height.toNat, s.width.toNat)
      | _ => pure (usedH, usedW)

  let src1Row := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
  let srcStageBytes := alignUp (mPoolInRows usedH kh sy pt outH th false * src1Row) aneDmaLineBytes
  let drow := 2 * min (alignUp outW 8) (max stripW 32)
  let resStageBytes ←
    if resIsL2 then pure 0
    else if direct then pure (mPeDirectResBytes c drow th)
    else pure (alignUp (th * (← requireWrite task.writes regResRowStride "resRowStride").value.toNat) aneDmaLineBytes)

  let (srcPort, srcL2Acc, srcDramAcc?) ← decodeSrcPort3D st.info task.writes src1Cfg
    c fullH fullW srcStageBytes
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    .src1L2 .src1Stage .src1Dma ctx
  let (resPort, resL2Acc, resDramAcc?) ← decodeResPort3D st.info task.writes resIsL2
    c outH outW resStageBytes ctx

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if let some da := srcDramAcc? then dramAccs := dramAccs.push da
  if let some da := resDramAcc? then dramAccs := dramAccs.push da

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .pePool
    engine := .pe
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let isMax := peOpVal == 0x00000002
  let excludePad := peOpVal == 0x00000000
  if !isMax && peOpVal != 0x00000000 && peOpVal != 0x00000001 then
    throw s!"trap ({ctx}): illegal pePool opcode {toHex peOpVal.toNat}"

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for ch in [:c] do
    for oy in [:outH] do
      for ox in [:outW] do
        if isMax then
          let mut best : α := AneScalar.negInf
          let mut anyValid := false
          for ky in [:kh] do
            let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
            if iyInt >= 0 && iyInt < (usedH : Int) then
              let iy := iyInt.toNat
              for kx in [:kw] do
                let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
                if ixInt >= 0 && ixInt < (usedW : Int) then
                  let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch iy ixInt.toNat)
                  best := if anyValid then AneScalar.max best v else v
                  anyValid := true
          let outVal := if anyValid then AneScalar.roundOut best else AneScalar.zero
          dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch oy ox) outVal resPort.region.label
        else
          let mut sum : α := AneScalar.zero
          let mut cnt : Nat := 0
          for ky in [:kh] do
            let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
            if iyInt >= 0 && iyInt < (usedH : Int) then
              let iy := iyInt.toNat
              for kx in [:kw] do
                let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
                if ixInt >= 0 && ixInt < (usedW : Int) then
                  let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch iy ixInt.toNat)
                  sum := AneScalar.add sum v
                  cnt := cnt + 1
          let denom := if excludePad then cnt else kh * kw
          let outVal := if denom == 0 then AneScalar.zero else AneScalar.roundOut (AneScalar.div sum (AneScalar.ofNat denom))
          dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch oy ox) outVal resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      pePoolTasks := st.stats.pePoolTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 5c: Planar Engine 4D Tensor Reduction (all 10 `ReduceOp`s). -/
def execPeReduce {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (peReduce)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx

  let w := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let sH := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let sC := (← requireWrite task.writes regCin "Cin").value.toNat
  let sD := (← decodeFieldChecked (dim16Layout "Din") (← requireWrite task.writes regDin "Din").value "val").toNat
  let sN := (← decodeFieldChecked (dim16Layout "BatchN") (← requireWrite task.writes regBatchN "BatchN").value "val").toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat
  if w == 0 || sH == 0 || sC == 0 || sD == 0 || sN == 0 || th == 0 then
    throw s!"trap ({ctx}): invalid PE reduce dims (N={sN}, C={sC}, H={sH}, D={sD}, W={w}, TH={th})"

  let opVal := match findWrite task.writes regPeOp with | some wr => wr.value | none => 0
  let legalOp :=
    opVal == 0x0000 || opVal == 0x0002 || opVal == 0x0003 || opVal == 0x0010 ||
    opVal == 0x01c0 || opVal == 0x1000 || opVal == 0x2010 || opVal == 0x3010
  if !legalOp then
    throw s!"trap ({ctx}): illegal PE reduce opcode {toHex opVal.toNat}"
  let reducer := (← decodeFieldChecked peReduceOpLayout opVal "reducer").toNat
  let preOp := (← decodeFieldChecked peReduceOpLayout opVal "preOp").toNat
  let postOp := (← decodeFieldChecked peReduceOpLayout opVal "postOp").toNat
  let redScale? : Option α := (findWrite task.writes regPeRedScale).map (fun wr => AneScalar.ofF32 wr.value)
  let eps? : Option α := (findWrite task.writes regPeEps).map (fun wr => AneScalar.ofF32 wr.value)

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, _) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let mut dramAccs : Array VerifiedDramAccess := #[]
  let srcBaseL2 := (← requireWrite task.writes regSrc1Base "src1Base").value.toNat
  let (srcPort, srcL2Acc) ←
    if src1Cfg.isL2 then
      let inCh := 2 * alignUp w 8
      let strC := match findWrite task.writes regSrc1ChanStride with | some wr => wr.value.toNat | none => 0
      let strH := match findWrite task.writes regSrc1RowStride with | some wr => wr.value.toNat | none => 0
      let strD := match findWrite task.writes regSrc1RowBytesA with | some wr => wr.value.toNat | none => 0
      let strN := match findWrite task.writes regSrc1RowBytesB with | some wr => wr.value.toNat | none => 0
      let rawSpan := (sC - 1) * strC + (sH - 1) * strH + (sD - 1) * strD + (sN - 1) * strN + inCh
      let l2Bytes := alignUp rawSpan aneDmaLineBytes
      let pd : PortDesc := { region := .l2, isL2 := true, baseOff := srcBaseL2, rowStride := strH, planeStride := strC, dStride := strD, nStride := strN }
      pure (pd, { lo := srcBaseL2, hi := srcBaseL2 + l2Bytes, isWrite := false, role := .src1L2 })
    else
      let (_, tgt, off) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      let (reg, resId, cap) ← barTargetToMemRegion st.info tgt true false ctx
      if off % aneDmaLineBytes != 0 then
        throw s!"trap (peReduce src alignment): {ctx} base offset {toHex off} is not 64B-aligned"
      let strH := match findWrite task.writes regSrc1DmaRowStride with | some wr => wr.value.toNat | none => 0
      let strC := match findWrite task.writes regSrc1DmaPlaneStride with | some wr => wr.value.toNat | none => 0
      let strD := match findWrite task.writes regSrc1DmaDStride with | some wr => wr.value.toNat | none => 0
      let strN := match findWrite task.writes regSrc1DmaNStride with | some wr => wr.value.toNat | none => 0
      if strH % aneDmaLineBytes != 0 || strC % aneDmaLineBytes != 0 || strD % aneDmaLineBytes != 0 || strN % aneDmaLineBytes != 0 then
        throw s!"trap (peReduce src alignment): {ctx} strides ({strH}, {strC}, {strD}, {strN}) not 64B-aligned"
      let rawExt := 2 * w + (sH - 1) * strH + (sC - 1) * strC + (sD - 1) * strD + (sN - 1) * strN
      let ext := alignUp rawExt aneDmaLineBytes
      if off + ext > cap then
        throw s!"trap (peReduce src OOB): {ctx} [{toHex off}, {toHex (off + ext)}) exceeds {reg.label} capacity {cap}"
      dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + ext, isWrite := false, port := .src1Dma }
      let expU := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
      let stageBytes := alignUp (th * expU) aneDmaLineBytes
      let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := strH, planeStride := strC, dStride := strD, nStride := strN }
      pure (pd, { lo := srcBaseL2, hi := srcBaseL2 + stageBytes, isWrite := true, role := .src1Stage })

  let resBaseL2 := (← requireWrite task.writes regResBase "resBase").value.toNat
  let (resPort, resL2Acc) ←
    if resIsL2 then
      let strC := match findWrite task.writes regResChanStride with | some wr => wr.value.toNat | none => 0
      let strN := match findWrite task.writes regResRowBytesB with | some wr => wr.value.toNat | none => 0
      let l2Bytes := alignUp (sN * sC * 16) aneDmaLineBytes
      let pd : PortDesc := { region := .l2, isL2 := true, baseOff := resBaseL2, rowStride := 0, planeStride := strC, nStride := strN }
      pure (pd, { lo := resBaseL2, hi := resBaseL2 + l2Bytes, isWrite := true, role := .resL2 })
    else
      let (_, tgt, off) ← resolveBarPair st.info task.writes regResBaseLo regResBaseHi "resBaseLo" "resBaseHi" ctx
      let (reg, resId, cap) ← barTargetToMemRegion st.info tgt false true ctx
      if off % aneDmaLineBytes != 0 then
        throw s!"trap (peReduce res alignment): {ctx} base offset {toHex off} is not 64B-aligned"
      let strC := match findWrite task.writes regResDmaPlaneStride with | some wr => wr.value.toNat | none => 0
      let strN := match findWrite task.writes regResDmaNStride with | some wr => wr.value.toNat | none => 0
      if (sC > 1 && (strC < aneDmaLineBytes || strC % aneDmaLineBytes != 0)) ||
         (sN > 1 && (strN < aneDmaLineBytes || strN % aneDmaLineBytes != 0)) then
        throw s!"trap (peReduce res alignment): {ctx} strides (strC={strC}, strN={strN}) invalid"
      let ext := (sC - 1) * strC + (sN - 1) * strN + aneDmaLineBytes
      if off + ext > cap then
        throw s!"trap (peReduce res OOB): {ctx} [{toHex off}, {toHex (off + ext)}) exceeds {reg.label} capacity {cap}"
      -- Mirror Vane.Verify.verifyPeReduceTaskMulti: both standard and swapped tight (N, C) layouts densely cover the slab
      let stdTight := (sC <= 1 || strC == aneDmaLineBytes) && (sN <= 1 || strN == sC * aneDmaLineBytes)
      let swapTight := (sN <= 1 || strN == aneDmaLineBytes) && (sC <= 1 || strC == sN * aneDmaLineBytes)
      let cov : WriteCoverage :=
        if stdTight || swapTight then .dense off (off + sN * sC * aneDmaLineBytes)
        else .sparse
      dramAccs := dramAccs.push { resource := resId, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov }
      let pd : PortDesc := { region := reg, isL2 := false, baseOff := off, rowStride := 0, planeStride := strC, nStride := strN }
      pure (pd, { lo := resBaseL2, hi := resBaseL2 + 2048, isWrite := true, role := .resStage })

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .peReduce
    engine := .pe
    isNeCompute := false
    isMultiBatch := sN > 1
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for ni in [:sN] do
    for ci in [:sC] do
      let mut acc : α :=
        if reducer == 2 then AneScalar.negInf
        else if reducer == 3 then AneScalar.posInf
        else AneScalar.zero
      let mut firstElem := true
      for hi in [:sH] do
        for di in [:sD] do
          for xi in [:w] do
            let rawV ← readRegionElem srcMem srcPort.region (srcPort.byteOffset ni di ci hi xi)
            let v : α :=
              if preOp == 0x01 then AneScalar.mul rawV rawV
              else if preOp == 0x1c then AneScalar.abs rawV
              else rawV
            if reducer == 0 then
              acc := AneScalar.add acc v
            else if reducer == 2 then
              acc := if firstElem then v else AneScalar.max acc v
            else if reducer == 3 then
              acc := if firstElem then v else AneScalar.min acc v
            firstElem := false
      if let some sc := redScale? then
        acc := AneScalar.mul acc sc
      if let some ep := eps? then
        acc := AneScalar.add acc ep
      let finalVal : α :=
        if postOp == 1 then AneScalar.div AneScalar.one acc
        else if postOp == 2 then AneScalar.rsqrt acc
        else if postOp == 3 then AneScalar.sqrt acc
        else acc
      dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset ni 0 ci 0 0) (AneScalar.roundOut finalVal) resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      peReduceTasks := st.stats.peReduceTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 2b: Weightless NE Window Pooling (`max`, `avg`, `min`). -/
def execNePool {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (nePool)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx

  let usedW := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let usedH := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let c := (← requireWrite task.writes regCin "Cin").value.toNat
  let outW := (← decodeFieldChecked (dim16Layout "Wout") (← requireWrite task.writes regWout "Wout").value "val").toNat
  let outH := (← decodeFieldChecked (dim16Layout "Hout") (← requireWrite task.writes regHout "Hout").value "val").toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat

  let wConvCfg ← requireWrite task.writes regConvCfg "convCfg"
  let kw := (← decodeFieldChecked convCfgLayout wConvCfg.value "kw").toNat
  let kh := (← decodeFieldChecked convCfgLayout wConvCfg.value "kh").toNat
  let sx := (← decodeFieldChecked convCfgLayout wConvCfg.value "sx").toNat
  let sy := (← decodeFieldChecked convCfgLayout wConvCfg.value "sy").toNat
  let pl := (← decodeFieldChecked convCfgLayout wConvCfg.value "pl").toNat
  let pt := (← decodeFieldChecked convCfgLayout wConvCfg.value "pt").toNat

  let wNeCommon ← requireWrite task.writes regNeCommon "neCommon"
  let f := (← decodeFieldChecked neCommonLayout wNeCommon.value "F").toNat
  let wNeTile ← requireWrite task.writes regNeTile "neTile"
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat
  let neOpVal := (← requireWrite task.writes regNeOp "neOp").value
  let scaleBits := (← decodeFieldChecked neScaleLayout (← requireWrite task.writes regNeScale "neScale").value "val").toUInt16
  let scaleVal : α := AneScalar.ofF16 scaleBits

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let (fullH, fullW) ←
    if src1Cfg.isL2 then pure (usedH, usedW)
    else
      let (_, tgt, _) ← resolveBarPair st.info task.writes regSrc1BaseLo regSrc1BaseHi "src1BaseLo" "src1BaseHi" ctx
      match tgt with
      | .surface s => pure (s.height.toNat, s.width.toNat)
      | _ => pure (usedH, usedW)

  let src1Row := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
  let srcStageBytes := alignUp (mPoolInRows usedH kh sy pt outH th true * src1Row) aneDmaLineBytes
  let resStageBytes ←
    if resIsL2 then pure 0
    else if direct then pure (((1 : Nat) <<< (f + fat)) * 512)
    else pure (alignUp (th * (← requireWrite task.writes regResRowStride "resRowStride").value.toNat) aneDmaLineBytes)

  let (srcPort, srcL2Acc, srcDramAcc?) ← decodeSrcPort3D st.info task.writes src1Cfg
    c fullH fullW srcStageBytes
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    .src1L2 .src1Stage .src1Dma ctx
  let (resPort, resL2Acc, resDramAcc?) ← decodeResPort3D st.info task.writes resIsL2
    c outH outW resStageBytes ctx

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if let some da := srcDramAcc? then dramAccs := dramAccs.push da
  if let some da := resDramAcc? then dramAccs := dramAccs.push da

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .nePool
    engine := .ne
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for ch in [:c] do
    for oy in [:outH] do
      for ox in [:outW] do
        if neOpVal == nePoolMaxOpValue || neOpVal == nePoolMinOpValue then
          let isMax := neOpVal == nePoolMaxOpValue
          let mut best : α := if isMax then AneScalar.negInf else AneScalar.posInf
          let mut anyValid := false
          for ky in [:kh] do
            let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
            if iyInt >= 0 && iyInt < (usedH : Int) then
              let iy := iyInt.toNat
              for kx in [:kw] do
                let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
                if ixInt >= 0 && ixInt < (usedW : Int) then
                  let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch iy ixInt.toNat)
                  best := if anyValid then (if isMax then AneScalar.max best v else AneScalar.min best v) else v
                  anyValid := true
          let outVal := if anyValid then AneScalar.roundOut best else AneScalar.zero
          dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch oy ox) outVal resPort.region.label
        else if neOpVal == nePoolSumOpValue then
          let mut sum : α := AneScalar.zero
          for ky in [:kh] do
            let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
            if iyInt >= 0 && iyInt < (usedH : Int) then
              let iy := iyInt.toNat
              for kx in [:kw] do
                let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
                if ixInt >= 0 && ixInt < (usedW : Int) then
                  let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch iy ixInt.toNat)
                  sum := AneScalar.add sum v
          let outVal := AneScalar.roundOut (AneScalar.mul sum scaleVal)
          dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 ch oy ox) outVal resPort.region.label
        else
          throw s!"trap ({ctx}): illegal nePool neOp {toHex neOpVal.toNat}"

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      nePoolTasks := st.stats.nePoolTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

/-- Engine 2c: Weightless NE Channel Reduction (`max`, `min`, `sum`, `mean` over `C` -> `Cout = 1`). -/
def execNeChannelReduce {α : Type} [AneScalar α]
    (st : AneState α) (task : DecodedTask) : Except String (AneState α) := do
  let ctx := s!"task {task.taskIndex} (neChannelReduce)"
  let isFirst := st.hazard.footprints.isEmpty
  let isLast := st.hazard.footprints.size + 1 == st.totalTasks
  let hasPriorNe := st.hazard.latestNe.isSome
  let hasPriorPe := st.hazard.latestPe.isSome
  let (_, _, h7, _) ← decodeHeaderMeta task ctx

  let w := (← decodeFieldChecked (dim16Layout "Win") (← requireWrite task.writes regWin "Win").value "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← requireWrite task.writes regHin "Hin").value "val").toNat
  let c := (← requireWrite task.writes regCin "Cin").value.toNat
  let th := (← decodeFieldChecked (dim16Layout "TH") (← requireWrite task.writes regTH "TH").value "val").toNat

  let wNeCommon ← requireWrite task.writes regNeCommon "neCommon"
  let f := (← decodeFieldChecked neCommonLayout wNeCommon.value "F").toNat
  let wNeTile ← requireWrite task.writes regNeTile "neTile"
  let fat := (← decodeFieldChecked neTileLayout wNeTile.value "fat").toNat
  let neOpVal := (← requireWrite task.writes regNeOp "neOp").value
  let scaleBits := (← decodeFieldChecked neScaleLayout (← requireWrite task.writes regNeScale "neScale").value "val").toUInt16
  let scaleVal : α := AneScalar.ofF16 scaleBits

  let src1Cfg ← decodeSrcCfg "src1Cfg" (← requireWrite task.writes regSrc1Cfg "src1Cfg").value isFirst hasPriorNe hasPriorPe ctx
  let (resIsL2, direct) ← decodeResCfg (← requireWrite task.writes regResCfg "resCfg").value isLast ctx
  let (src1DepKind, src1DepDist) ← decodeSrcDepFields task.writes regSrc1Dep "src1Dep"

  let src1Row := (← requireWrite task.writes regSrc1RowStride "src1RowStride").value.toNat
  let srcStageBytes := alignUp (th * src1Row) aneDmaLineBytes
  let resStageBytes ←
    if resIsL2 then pure 0
    else if direct then pure (((1 : Nat) <<< (f + fat)) * 512)
    else pure (alignUp (th * (← requireWrite task.writes regResRowStride "resRowStride").value.toNat) aneDmaLineBytes)

  let (srcPort, srcL2Acc, srcDramAcc?) ← decodeSrcPort3D st.info task.writes src1Cfg
    c h w srcStageBytes
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    .src1L2 .src1Stage .src1Dma ctx
  let (resPort, resL2Acc, resDramAcc?) ← decodeResPort3D st.info task.writes resIsL2
    1 h w resStageBytes ctx

  let mut dramAccs : Array VerifiedDramAccess := #[]
  if let some da := srcDramAcc? then dramAccs := dramAccs.push da
  if let some da := resDramAcc? then dramAccs := dramAccs.push da

  let fp : VerifiedTaskFootprint := {
    taskIndex := task.taskIndex
    kind := .neChannelReduce
    engine := .ne
    isNeCompute := false
    liveL2Mask := h7
    l2Accesses := #[srcL2Acc, resL2Acc]
    dramAccesses := dramAccs
    sync := {
      src1WaitNe5 := src1Cfg.waitNe5
      src1WaitPe22 := src1Cfg.waitPe22
      src1HandoffNe := src1Cfg.handoffNe
      src1HandoffPe := src1Cfg.handoffPe
      src1DepKind := src1DepKind
      src1DepDist := src1DepDist
      hasSrc1Dma := !src1Cfg.isL2
    }
  }
  let (hazard', peakL2, peakScratch, hChecks) ← checkAndRecordHazards st.hazard fp ctx

  let srcMem := st.mem
  let (memMid, dstBuf0, dstCap) ← takeRegionBuf st.mem resPort.region
  let mut dstBuf := dstBuf0
  for y in [:h] do
    for x in [:w] do
      let outVal ←
        if neOpVal == nePoolMaxOpValue || neOpVal == nePoolMinOpValue then
          let isMax := neOpVal == nePoolMaxOpValue
          let mut best ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 0 y x)
          for ch in [1 : c] do
            let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch y x)
            best := if isMax then AneScalar.max best v else AneScalar.min best v
          pure (AneScalar.roundOut best)
        else if neOpVal == nePoolSumOpValue then
          let mut sum : α := AneScalar.zero
          for ch in [:c] do
            let v ← readRegionElem srcMem srcPort.region (srcPort.byteOffset 0 0 ch y x)
            sum := AneScalar.add sum v
          pure (AneScalar.roundOut (AneScalar.mul sum scaleVal))
        else
          throw s!"trap ({ctx}): illegal neChannelReduce neOp {toHex neOpVal.toNat}"
      dstBuf ← writeElemChecked dstBuf dstCap (resPort.byteOffset 0 0 0 y x) outVal resPort.region.label

  let memFinal := putRegionBuf memMid resPort.region dstBuf
  pure {
    st with
    mem := memFinal
    hazard := hazard'
    stats := {
      st.stats with
      tasksExecuted := st.stats.tasksExecuted + 1
      neChannelReduceTasks := st.stats.neChannelReduceTasks + 1
      peakL2Bytes := max st.stats.peakL2Bytes peakL2
      peakScratchBytes := max st.stats.peakScratchBytes peakScratch
      hazardChecks := st.stats.hazardChecks + hChecks
    }
  }

-- ============================================================================
-- 8. Step-Level & Whole-Stream Execution API (`execTask`, `execTasks`, `execHwxBytes`)
-- ============================================================================

/-- Reject duplicate register writes within a single decoded task (matching `Vane.Verify`). -/
def checkNoDuplicateWrites (task : DecodedTask) : Except String Unit := do
  for i in [:task.writes.size] do
    let a := task.writes[i]!.byteAddr
    for j in [i + 1 : task.writes.size] do
      if task.writes[j]!.byteAddr == a then
        throw s!"trap (duplicate register): task {task.taskIndex} writes {toHex a} more than once"

/-- Execute one decoded hardware `DecodedTask` on `AneState α`, dispatching strictly
    from its real hardware register words via `Vane.Verify.classifyTask`. -/
def execTask {α : Type} [AneScalar α] (st : AneState α) (task : DecodedTask) :
    Except String (AneState α) := do
  checkNoDuplicateWrites task
  match classifyTask task with
  | .neConv => execNeConv st task
  | .neAct => execNeAct st task
  | .neMatmul => execNeMatmul st task
  | .neView => execNeView st task
  | .peOp => execPeOp st task
  | .pePool => execPePool st task
  | .peReduce => execPeReduce st task
  | .nePool => execNePool st task
  | .neChannelReduce => execNeChannelReduce st task
  | .unknown => throw s!"trap (unknown task): task {task.taskIndex} has unrecognized register signature"

/-- Execute a sequence of decoded hardware tasks on `AneState α`, followed by end-of-stream
    S2/S5 live-L2 bitmask (`header[7]`) integrity verification (even for single-task streams). -/
def execTasks {α : Type} [AneScalar α] (st : AneState α) (tasks : Array DecodedTask) :
    Except String (AneState α) := do
  if tasks.isEmpty then
    throw "trap (empty task stream): HWX contains 0 tasks"
  if tasks.size > aneMaxTasks then
    throw s!"trap (task limit): task count {tasks.size} exceeds hardware limit {aneMaxTasks}"
  let mut cur := st
  for task in tasks do
    cur ← execTask cur task
  verifyL2LiveIntegrity cur.hazard.footprints
  pure cur

/-- Initialize an `AneState α` from a validated `HwxInfo`, raw HWX bytes, and input surface arrays
    (in HWX `.input` surface order). -/
def initAneState {α : Type} [AneScalar α]
    (hwxBytes : ByteArray) (info : HwxInfo) (totalTasks : Nat) (inputs : Array (Array α)) :
    Except String (AneState α) := do
  let inputSurfs := info.surfaces.filter (fun s => s.direction == .input)
  if inputs.size != inputSurfs.size then
    throw s!"input count mismatch: got {inputs.size} input buffer(s), HWX declares {inputSurfs.size} input surface(s)"

  let mut surfBufs : Array (Array α) := Array.mkEmpty info.surfaces.size
  let mut surfCaps : Array Nat := Array.mkEmpty info.surfaces.size
  let mut surfDirs : Array SurfaceDirection := Array.mkEmpty info.surfaces.size
  let mut inIdx := 0
  for s in info.surfaces do
    let cap := min s.span.toNat s.sect.size.toNat
    surfCaps := surfCaps.push cap
    surfDirs := surfDirs.push s.direction
    match s.direction with
    | .input =>
      let arr := inputs[inIdx]!
      if arr.size * 2 < cap then
        throw s!"input[{inIdx}] ('{s.shortName}'): element count {arr.size} ({arr.size * 2}B) < required span {cap}B"
      surfBufs := surfBufs.push arr
      inIdx := inIdx + 1
    | .output =>
      surfBufs := surfBufs.push (Array.replicate (cap / 2) AneScalar.zero)

  let kernBytes ← match info.kernelSection with
    | some kSec => readSlice hwxBytes kSec.offset.toNat kSec.size.toNat
    | none => pure ByteArray.empty

  let scratchCap := match info.scratchSection with
    | some sc => sc.size.toNat
    | none => 0

  let mem : AneMem α := {
    surfaces := surfBufs
    surfaceCaps := surfCaps
    surfaceDirs := surfDirs
    l2 := #[]
    scratch := Array.replicate (scratchCap / 2) AneScalar.zero
    scratchCap := scratchCap
    kern := kernBytes
  }
  pure { info := info, totalTasks := totalTasks, mem := mem }

/-- Result of executing a raw `.hwx` binary on the ANE hardware machine model. -/
structure SimResult where
  info : HwxInfo
  outputs : Array ByteArray
  stats : SimStats

/-- Execute a pre-validated HWX binary on `AneScalar α` input surface arrays
    (avoiding redundant `validateHwx` calls). -/
def execHwxPolyWithInfo {α : Type} [AneScalar α]
    (hwxBytes : ByteArray) (info : HwxInfo) (inputs : Array (Array α)) :
    Except String (Array (Array α) × HwxInfo × SimStats) := do
  let textBytes ← readSlice hwxBytes info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target textBytes
  let st0 ← initAneState hwxBytes info tasks.size inputs
  let st1 ← execTasks st0 tasks
  let mut outs : Array (Array α) := #[]
  for i in [:info.surfaces.size] do
    if info.surfaces[i]!.direction == .output then
      outs := outs.push st1.mem.surfaces[i]!
  pure (outs, info, st1.stats)

/-- Execute a raw `.hwx` binary directly through `Vane.Hwx.validateHwx` +
    `Vane.Register.decodeTaskStream` on `AneScalar α` input surface arrays,
    returning output surface arrays and full execution statistics. -/
def execHwxPoly {α : Type} [AneScalar α]
    (hwxBytes : ByteArray) (inputs : Array (Array α)) :
    Except String (Array (Array α) × HwxInfo × SimStats) := do
  let info ← validateHwx hwxBytes
  execHwxPolyWithInfo hwxBytes info inputs

/-- Execute a raw `.hwx` binary with raw fp16 input surface `ByteArray`s (in HWX input surface order),
    returning output surface `ByteArray`s (exact `surf.span` bytes, matching `vane-runner` 1:1)
    and full `SimStats`. -/
def execHwxBytesWithStats (hwxBytes : ByteArray) (inputs : Array ByteArray) :
    Except String SimResult := do
  let info ← validateHwx hwxBytes
  let inputSurfs := info.surfaces.filter (fun s => s.direction == .input)
  if inputs.size != inputSurfs.size then
    throw s!"input count mismatch: got {inputs.size} input file(s), HWX declares {inputSurfs.size} input surface(s)"
  let mut inArrs : Array (Array Float) := Array.mkEmpty inputs.size
  for i in [:inputs.size] do
    let s := inputSurfs[i]!
    let spanBytes := min s.span.toNat s.sect.size.toNat
    if inputs[i]!.size > s.vmSize.toNat then
      throw s!"input[{i}] ('{s.shortName}'): byte size {inputs[i]!.size} exceeds surface vmSize {s.vmSize}"
    let arr ← decodeFp16Buffer (α := Float) inputs[i]! spanBytes s!"input[{i}] ('{s.shortName}')"
    inArrs := inArrs.push arr
  let (outArrs, info', stats) ← execHwxPolyWithInfo (α := Float) hwxBytes info inArrs
  let outSurfs := info'.surfaces.filter (fun s => s.direction == .output)
  let mut outBytes : Array ByteArray := Array.mkEmpty outArrs.size
  for i in [:outArrs.size] do
    let spanBytes := min outSurfs[i]!.span.toNat outSurfs[i]!.sect.size.toNat
    outBytes := outBytes.push (encodeFp16Buffer outArrs[i]! spanBytes)
  pure { info := info', outputs := outBytes, stats := stats }

/-- Top-level executable `.hwx` simulator: takes raw `.hwx` bytes + input surface bytes
    (in HWX input surface order) and returns output surface bytes matching `vane-runner` 1:1. -/
def execHwxBytes (hwxBytes : ByteArray) (inputs : Array ByteArray) :
    Except String (Array ByteArray) := do
  let res ← execHwxBytesWithStats hwxBytes inputs
  pure res.outputs

-- ============================================================================
-- 9. FP16 Surface Packing, Unpacking & Comparison Helpers (Shared by CLI & Tests)
-- ============================================================================

/-- Pack a contiguous row-major `[N, C, H, W]` `Array Float` into ANE 64B-row-strided fp16 bytes. -/
def packFp16Surface4D (n c h w : Nat) (vals : Array Float) : Except String ByteArray := do
  let expected := n * c * h * w
  if vals.size != expected then
    throw s!"packFp16Surface4D: element count {vals.size} != {n}*{c}*{h}*{w}={expected}"
  let rowSt := alignUp (2 * w) aneDmaLineBytes
  let planeSt := h * rowSt
  let batchSt := c * planeSt
  let totalBytes := n * batchSt
  let mut out := zeroBytes totalBytes
  for ni in [:n] do
    for ci in [:c] do
      for yi in [:h] do
        let rowOff := ni * batchSt + ci * planeSt + yi * rowSt
        for xi in [:w] do
          let idx := ((ni * c + ci) * h + yi) * w + xi
          let bits := floatToF16CanonicalZero vals[idx]!
          let off := rowOff + 2 * xi
          out := out.set! off (bits &&& 0xff).toUInt8
          out := out.set! (off + 1) ((bits >>> 8) &&& 0xff).toUInt8
  pure out

/-- Unpack ANE 64B-row-strided fp16 bytes into a contiguous row-major `[N, C, H, W]` `Array Float`. -/
def unpackFp16Surface4D (n c h w : Nat) (bs : ByteArray) : Except String (Array Float) := do
  let rowSt := alignUp (2 * w) aneDmaLineBytes
  let planeSt := h * rowSt
  let batchSt := c * planeSt
  let minBytes := n * batchSt
  if bs.size < minBytes then
    throw s!"unpackFp16Surface4D: byte size {bs.size} < required {minBytes}"
  let mut out : Array Float := Array.mkEmpty (n * c * h * w)
  for ni in [:n] do
    for ci in [:c] do
      for yi in [:h] do
        let rowOff := ni * batchSt + ci * planeSt + yi * rowSt
        for xi in [:w] do
          let bits ← readU16LE bs (rowOff + 2 * xi)
          out := out.push (f16ToFloat bits)
  pure out

/-- FP16 comparison metrics matching `vane-runner` / `internal/ref.CompareFP16Bytes`. -/
structure Fp16Comparison where
  maxAbs : Float
  maxRel : Float
  rmse : Float
  maxUlp : Nat
  exactCount : Nat
  totalElements : Nat
  nonfiniteMismatches : Nat
  passed : Bool
  deriving Repr, BEq

/-- Unsigned ULP distance between two finite IEEE-754 binary16 bit patterns. -/
def f16UlpDistance (a b : UInt16) : Nat :=
  let toOrdered (h : UInt16) : Int :=
    if (h &&& 0x7fff) == 0 then 0
    else if (h &&& 0x8000) != 0 then -((h &&& 0x7fff).toNat : Int)
    else ((h &&& 0x7fff).toNat : Int)
  (toOrdered a - toOrdered b).natAbs

/-- Compare two raw little-endian fp16 byte arrays (`actual` vs `expected`), matching
    `vane-runner`'s `CompareFP16Bytes` semantics 1:1. -/
def compareFp16Bytes (actual expected : ByteArray) (atol rtol : Float := 1e-3) :
    Except String Fp16Comparison := do
  if actual.size != expected.size then
    throw s!"fp16 byte length mismatch: actual {actual.size} != expected {expected.size}"
  if actual.size % 2 != 0 then
    throw s!"fp16 byte length {actual.size} is not a multiple of 2"
  let total := actual.size / 2
  if total == 0 then
    return { maxAbs := 0.0, maxRel := 0.0, rmse := 0.0, maxUlp := 0, exactCount := 0, totalElements := 0, nonfiniteMismatches := 0, passed := true }

  let mut maxAbs : Float := 0.0
  let mut maxRel : Float := 0.0
  let mut sqErrSum : Float := 0.0
  let mut finiteCount : Nat := 0
  let mut exactCount : Nat := 0
  let mut maxUlp : Nat := 0
  let mut nonfiniteMismatches : Nat := 0
  let mut tolOk : Bool := true

  for i in [:total] do
    let ah ← readU16LE actual (2 * i)
    let eh ← readU16LE expected (2 * i)
    let aNaN := f16IsNaN ah
    let eNaN := f16IsNaN eh
    if aNaN || eNaN then
      if aNaN && eNaN then exactCount := exactCount + 1
      else nonfiniteMismatches := nonfiniteMismatches + 1
    else
      let aInf := f16IsInf ah
      let eInf := f16IsInf eh
      if aInf || eInf then
        if aInf && eInf && (ah &&& 0x8000) == (eh &&& 0x8000) then
          exactCount := exactCount + 1
        else
          nonfiniteMismatches := nonfiniteMismatches + 1
      else
        finiteCount := finiteCount + 1
        let af := f16ToFloat ah
        let ef := f16ToFloat eh
        if af == ef then exactCount := exactCount + 1
        let diff := Float.abs (af - ef)
        if diff > maxAbs then maxAbs := diff
        sqErrSum := sqErrSum + diff * diff
        let denom := Float.abs ef
        let rel :=
          if diff == 0.0 then 0.0
          else if denom > 0.0 then diff / denom
          else Float.ofBits 0x7ff0000000000000
        if rel > maxRel then maxRel := rel
        let ulp := f16UlpDistance ah eh
        if ulp > maxUlp then maxUlp := ulp
        if diff > atol + rtol * denom then
          tolOk := false

  let rmse := if finiteCount > 0 then Float.sqrt (sqErrSum / Float.ofNat finiteCount) else 0.0
  pure {
    maxAbs := maxAbs
    maxRel := maxRel
    rmse := rmse
    maxUlp := maxUlp
    exactCount := exactCount
    totalElements := total
    nonfiniteMismatches := nonfiniteMismatches
    passed := nonfiniteMismatches == 0 && tolOk
  }

end Vane.Semantics.AneMachine
