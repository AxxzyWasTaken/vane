import Test.Harness
import Test.C4
import Vane.Semantics.AneMachine

-- ===========================================================================
-- Sub-Milestone C5c Part 1 Tests: Living Executable ANE Hardware Machine Model
-- ===========================================================================

namespace C5cSimTests

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Tiling
open Vane.Quant
open Vane.Lut
open Vane.Pool
open Vane.Pe
open Vane.Conv
open Vane.Conv1x1
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Machine
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Semantics.AneMachine

/-- Reference mathematical evaluation of `LutSpec` in float64 (independent of the hardware
    128B LUT table stored in `__KERN_0`). -/
private def evalLutMathF64 (spec : LutSpec) (x : Float) : Float :=
  match spec with
  | .relu6 => if x < 0.0 then 0.0 else if x > 6.0 then 6.0 else x
  | .clip lo hi => if x < lo then lo else if x > hi then hi else x
  | .leakyRelu alpha => if x >= 0.0 then x else alpha * x
  | .abs => Float.abs x
  | .sign => if x > 0.0 then 1.0 else if x < 0.0 then -1.0 else 0.0
  | .threshold a => if x < a then a else x
  | .thresholdedRelu a => if x > a then x else 0.0
  | .hardSigmoid alpha beta =>
    let y := alpha * x + beta
    if y < 0.0 then 0.0 else if y > 1.0 then 1.0 else y
  | .clampMax v => if x < v then v else x
  | .clampMin v => if x > v then v else x
  | .elu alpha => if x >= 0.0 then x else alpha * (Float.exp x - 1.0)
  | .tanh => Float.tanh x
  | .scaledTanh alpha beta => alpha * Float.tanh (beta * x)
  | .erf => erfApprox x
  | .sigmoid => 1.0 / (1.0 + Float.exp (-x))
  | .gelu =>
    let invSqrt2 := 0.707106781186547524400844362104849039
    0.5 * x * (1.0 + erfApprox (x * invSqrt2))
  | .silu => x / (1.0 + Float.exp (-x))
  | .exp2 => Float.exp (x * 0.693147180559945309417232121458176568)
  | .exp => Float.exp x
  | .sqrt => Float.sqrt x
  | .rsqrt eps => 1.0 / Float.sqrt (x + eps)
  | .inverse => 1.0 / x
  | .log2 => Float.log x / 0.693147180559945309417232121458176568

private def evalNeActMathF64 (act : NeActSpec) (x : Float) : Float :=
  match act with
  | .relu => if x < 0.0 then 0.0 else x
  | .copy => x
  | .lut spec => evalLutMathF64 spec x

/-- Dequantize a `QuantWeightSpec` into its logical float64 weight array (`[cout, ...]` row-major). -/
private def dequantSpecToF64 (q : QuantWeightSpec) (sh : List Nat) : Option (Array Float) :=
  let total := shapeProd sh
  if total == 0 || q.codes.size != total then none
  else
    let cout := sh.headD 1
    let perOut := if cout == 0 then 1 else total / cout
    some (Array.ofFn (n := total) fun idx =>
      let oc := idx.val / perOut
      let rawByte := q.codes.data.getD idx.val 0
      if q.format.isPalette then
        let palIdx := rawByte.toNat
        let bits := q.palette.getD palIdx 0
        f16ToFloat bits
      else
        let sc := if q.scales.size == 1 then q.scales.getD 0 1.0 else q.scales.getD oc 1.0
        let zpByte : UInt8 := match q.zeroPoints with
          | some zps => if zps.size == 1 then zps.getD 0 0 else zps.getD oc 0
          | none => 0
        let (qInt, zpInt) : Int × Int :=
          match q.format with
          | .int4 =>
            let s4 (b : UInt8) : Int :=
              let nib := (b &&& 0x0f).toNat
              if nib >= 8 then (nib : Int) - 16 else (nib : Int)
            (s4 rawByte, s4 zpByte)
          | .uint4 =>
            (((rawByte &&& 0x0f).toNat : Int), ((zpByte &&& 0x0f).toNat : Int))
          | .uint8 =>
            ((rawByte.toNat : Int), (zpByte.toNat : Int))
          | _ =>
            let s8 (b : UInt8) : Int := if b.toNat >= 128 then (b.toNat : Int) - 256 else (b.toNat : Int)
            (s8 rawByte, s8 zpByte)
        Float.ofInt (qInt - zpInt) * sc)

private def evalNeActF16Hw (act : NeActSpec) (x : Float) : Float :=
  let xb := floatToF16CanonicalZero x
  match act with
  | .relu => if f16ToFloat xb < 0.0 then 0.0 else f16ToFloat xb
  | .copy => f16ToFloat xb
  | .lut spec =>
    match buildLutTable spec with
    | .ok lp => f16ToFloat (evalLutTable lp.words lp.preScaleBits lp.inputShiftBits xb)
    | .error _ => evalLutMathF64 spec x

/-- Full float64 (or hardware fp16+LUT when `hwFp16 := true`) `OpSemantics CoreOp Float` covering
    all 13 `CoreOp` constructors (structural views delegated to `mkCoreSemantics`). -/
private def evalCoreFullF64Single (hwFp16 : Bool) (op : CoreOp) (ins : List (TensorVal Float)) (outTy : TensorType) :
    Option (TensorVal Float) :=
  let roundV (v : Float) : Float :=
    if hwFp16 then f16ToFloat (floatToF16CanonicalZero v) else v
  match op, ins with
  | .const pay, [] =>
    let sh := outTy.shape.toList
    match pay with
    | .quant q =>
      match dequantSpecToF64 q sh with
      | some vals => some { shape := sh, data := fun idx => vals.getD idx.val 0.0 }
      | none => none
    | _ =>
      match pay.toFloat64? with
      | none => none
      | some vals =>
        if vals.size == shapeProd sh then
          some { shape := sh, data := fun idx => roundV (vals.getD idx.val 0.0) }
        else none
  | .dequantize _, [x] =>
    let sh := outTy.shape.toList
    if shapeProd x.shape == shapeProd sh then
      some { shape := sh, data := fun idx => if h : idx.val < shapeProd x.shape then x.data ⟨idx.val, h⟩ else 0.0 }
    else none
  | .conv kh kw sh sw pads groups hasBias act, x :: w :: rest =>
    match x.shape, w.shape, outTy.shape.toList with
    | [1, cin, hi, wi], [cout, cinPerG, wkh, wkw], [1, coutO, ho, wo] =>
      if wkh != kh || wkw != kw || coutO != cout || groups == 0 ||
         cin % groups != 0 || cout % groups != 0 || cin / groups != cinPerG || pads.size != 4 then
        none
      else
        let biasOpt : Option (TensorVal Float) := if hasBias then rest.head? else none
        let pt := pads[0]!; let pl := pads[1]!
        let coutPerG := cout / groups
        let outTotal := cout * ho * wo
        let arr : Array Float := Id.run do
          let mut out := Array.replicate outTotal 0.0
          for oc in [:cout] do
            let g := oc / coutPerG
            let icBase := g * cinPerG
            let bVal := match biasOpt with
              | some bt => if hlt : oc < shapeProd bt.shape then bt.data ⟨oc, hlt⟩ else 0.0
              | none => 0.0
            for oy in [:ho] do
              for ox in [:wo] do
                let mut acc := bVal
                for icLocal in [:cinPerG] do
                  let ic := icBase + icLocal
                  for ky in [:kh] do
                    let iyInt : Int := (oy * sh + ky : Nat) - (pt : Int)
                    if iyInt >= 0 && iyInt < (hi : Int) then
                      let iy := iyInt.toNat
                      for kx in [:kw] do
                        let ixInt : Int := (ox * sw + kx : Nat) - (pl : Int)
                        if ixInt >= 0 && ixInt < (wi : Int) then
                          let ix := ixInt.toNat
                          let xIdx := (ic * hi + iy) * wi + ix
                          let wIdx := ((oc * cinPerG + icLocal) * kh + ky) * kw + kx
                          let xv := if h1 : xIdx < shapeProd x.shape then x.data ⟨xIdx, h1⟩ else 0.0
                          let wv := if h2 : wIdx < shapeProd w.shape then w.data ⟨wIdx, h2⟩ else 0.0
                          acc := acc + xv * wv
                let yv := match act with
                  | .none => roundV acc
                  | .relu => roundV (if acc < 0.0 then 0.0 else acc)
                  | .lut spec => if hwFp16 then evalNeActF16Hw (.lut spec) acc else evalLutMathF64 spec acc
                out := out.set! ((oc * ho + oy) * wo + ox) yv
          return out
        some { shape := [1, cout, ho, wo], data := fun idx => arr.getD idx.val 0.0 }
    | _, _, _ => none
  | .matmul trA trB scaleBits, [a, b] =>
    let outSh := outTy.shape.toList
    if a.shape.length < 2 || b.shape.length < 2 || outSh.length < 2 then none
    else
      let aRank := a.shape.length
      let bRank := b.shape.length
      let oRank := outSh.length
      let aR := a.shape.getD (aRank - 2) 0
      let aC := a.shape.getD (aRank - 1) 0
      let bR := b.shape.getD (bRank - 2) 0
      let bC := b.shape.getD (bRank - 1) 0
      let m := if trA then aC else aR
      let kA := if trA then aR else aC
      let kB := if trB then bC else bR
      let n := if trB then bR else bC
      if kA != kB || outSh.getD (oRank - 2) 0 != m || outSh.getD (oRank - 1) 0 != n then none
      else
        let batchOut := outSh.take (oRank - 2)
        let batchRank := batchOut.length
        let padBatch (sh : List Nat) : List Nat :=
          let bs := sh.take (sh.length - 2)
          if bs.length < batchRank then List.replicate (batchRank - bs.length) 1 ++ bs else bs
        let aBatch := padBatch a.shape
        let bBatch := padBatch b.shape
        let aMatSz := aR * aC
        let bMatSz := bR * bC
        let scale := f16ToFloat scaleBits
        let numBatches := shapeProd batchOut
        let outTotal := shapeProd outSh
        let arr : Array Float := Id.run do
          let mut out := Array.replicate outTotal 0.0
          for bi in [:numBatches] do
            let bCoords := unflatten batchOut bi
            let aBCoords := (List.range batchRank).map fun i =>
              if aBatch.getD i 1 == 1 then 0 else bCoords.getD i 0
            let bBCoords := (List.range batchRank).map fun i =>
              if bBatch.getD i 1 == 1 then 0 else bCoords.getD i 0
            let aBase := flatIndex aBatch aBCoords * aMatSz
            let bBase := flatIndex bBatch bBCoords * bMatSz
            let oBase := bi * m * n
            for mi in [:m] do
              for ni in [:n] do
                let mut acc := 0.0
                for ki in [:kA] do
                  let aIdx := aBase + (if trA then ki * aC + mi else mi * aC + ki)
                  let bIdx := bBase + (if trB then ni * bC + ki else ki * bC + ni)
                  let av := if h1 : aIdx < shapeProd a.shape then a.data ⟨aIdx, h1⟩ else 0.0
                  let bv := if h2 : bIdx < shapeProd b.shape then b.data ⟨bIdx, h2⟩ else 0.0
                  acc := acc + av * bv
                out := out.set! (oBase + mi * n + ni) (roundV (acc * scale))
          return out
        some { shape := outSh, data := fun idx => arr.getD idx.val 0.0 }
  | .elemBinary bop, [a, b] =>
    let outSh := outTy.shape.toList
    let rank := outSh.length
    let padShape (s : List Nat) : List Nat :=
      if s.length < rank then List.replicate (rank - s.length) 1 ++ s else s
    let aSh := padShape a.shape
    let bSh := padShape b.shape
    let outTotal := shapeProd outSh
    let arr : Array Float := Id.run do
      let mut out := Array.replicate outTotal 0.0
      for idx in [:outTotal] do
        let coords := unflatten outSh idx
        let aCoords := (List.range rank).map fun i =>
          if aSh.getD i 1 == 1 then 0 else coords.getD i 0
        let bCoords := (List.range rank).map fun i =>
          if bSh.getD i 1 == 1 then 0 else coords.getD i 0
        let aIdx := flatIndex aSh aCoords
        let bIdx := flatIndex bSh bCoords
        let av := if h1 : aIdx < shapeProd a.shape then a.data ⟨aIdx, h1⟩ else 0.0
        let bv := if h2 : bIdx < shapeProd b.shape then b.data ⟨bIdx, h2⟩ else 0.0
        let r := match bop with
          | .add => av + bv | .sub => av - bv | .mul => av * bv
          | .div => av / bv | .max => if av >= bv then av else bv | .min => if av <= bv then av else bv
        out := out.set! idx (roundV r)
      return out
    some { shape := outSh, data := fun idx => arr.getD idx.val 0.0 }
  | .elemUnary uop, [a] =>
    let outSh := outTy.shape.toList
    if shapeProd a.shape != shapeProd outSh then none
    else
      some {
        shape := outSh
        data := fun idx =>
          let x := if h1 : idx.val < shapeProd a.shape then a.data ⟨idx.val, h1⟩ else 0.0
          roundV (match uop with
          | .abs => Float.abs x
          | .neg => -x
          | .square => x * x
          | .log => Float.log x
          | .softplus => Float.log (1.0 + Float.exp x)
          | .scalarAdd b => x + f16ToFloat b
          | .scalarSub b => x - f16ToFloat b
          | .scalarRSub b => f16ToFloat b - x
          | .scalarMul b => x * f16ToFloat b
          | .scalarDiv b => x / f16ToFloat b
          | .linearAct sa sb => x * f16ToFloat sa + f16ToFloat sb)
      }
  | .lut act, [a] =>
    let outSh := outTy.shape.toList
    if shapeProd a.shape != shapeProd outSh then none
    else
      some {
        shape := outSh
        data := fun idx =>
          let x := if h1 : idx.val < shapeProd a.shape then a.data ⟨idx.val, h1⟩ else 0.0
          if hwFp16 then evalNeActF16Hw act x else evalNeActMathF64 act x
      }
  | .pool kind kh kw sh sw pad excl, [x] =>
    match x.shape, outTy.shape.toList with
    | [1, c, hi, wi], [1, cO, ho, wo] =>
      if c != cO then none
      else
        let (pt, pl) := match pad with
          | .valid => (0, 0)
          | .same =>
            let padH := if (ho - 1) * sh + kh > hi then (ho - 1) * sh + kh - hi else 0
            let padW := if (wo - 1) * sw + kw > wi then (wo - 1) * sw + kw - wi else 0
            (padH / 2, padW / 2)
          | .custom pt' _ pl' _ => (pt', pl')
        let outTotal := c * ho * wo
        let arr : Array Float := Id.run do
          let mut out := Array.replicate outTotal 0.0
          for ch in [:c] do
            for oy in [:ho] do
              for ox in [:wo] do
                let yv := match kind with
                  | .max => Id.run do
                    let mut best := 0.0
                    let mut first := true
                    for ky in [:kh] do
                      let iyInt : Int := (oy * sh + ky : Nat) - (pt : Int)
                      if iyInt >= 0 && iyInt < (hi : Int) then
                        for kx in [:kw] do
                          let ixInt : Int := (ox * sw + kx : Nat) - (pl : Int)
                          if ixInt >= 0 && ixInt < (wi : Int) then
                            let idx := (ch * hi + iyInt.toNat) * wi + ixInt.toNat
                            let v := if h1 : idx < shapeProd x.shape then x.data ⟨idx, h1⟩ else 0.0
                            best := if first then v else (if v >= best then v else best)
                            first := false
                    return best
                  | .avg => Id.run do
                    let mut sum := 0.0
                    let mut cnt : Nat := 0
                    for ky in [:kh] do
                      let iyInt : Int := (oy * sh + ky : Nat) - (pt : Int)
                      if iyInt >= 0 && iyInt < (hi : Int) then
                        for kx in [:kw] do
                          let ixInt : Int := (ox * sw + kx : Nat) - (pl : Int)
                          if ixInt >= 0 && ixInt < (wi : Int) then
                            let idx := (ch * hi + iyInt.toNat) * wi + ixInt.toNat
                            let v := if h1 : idx < shapeProd x.shape then x.data ⟨idx, h1⟩ else 0.0
                            sum := sum + v
                            cnt := cnt + 1
                    let denom := if excl then cnt else kh * kw
                    return if denom == 0 then 0.0 else sum / Float.ofNat denom
                out := out.set! ((ch * ho + oy) * wo + ox) yv
          return out
        some { shape := [1, c, ho, wo], data := fun idx => arr.getD idx.val 0.0 }
    | _, _ => none
  | .reduce rop axes keepDims epsBits, [x] =>
    let inSh := x.shape
    let rank := inSh.length
    let outSh := outTy.shape.toList
    let isRed (a : Nat) : Bool := axes.any (· == a)
    let redDims : List Nat := (List.range rank).filterMap fun a => if isRed a then some (inSh.getD a 1) else none
    let redCount := shapeProd redDims
    let outTotal := shapeProd outSh
    let eps := f16ToFloat epsBits
    let arr : Array Float := Id.run do
      let mut out := Array.replicate outTotal 0.0
      for oIdx in [:outTotal] do
        let oCoords := unflatten outSh oIdx
        let mut acc := 0.0
        let mut first := true
        for rIdx in [:redCount] do
          let rCoords := unflatten redDims rIdx
          let mut inCoords : List Nat := []
          let mut rCursor := 0
          let mut oCursor := 0
          for a in [:rank] do
            if isRed a then
              inCoords := inCoords ++ [rCoords.getD rCursor 0]
              rCursor := rCursor + 1
              if keepDims then oCursor := oCursor + 1
            else
              inCoords := inCoords ++ [oCoords.getD oCursor 0]
              oCursor := oCursor + 1
          let fIdx := flatIndex inSh inCoords
          let rawV := if h1 : fIdx < shapeProd inSh then x.data ⟨fIdx, h1⟩ else 0.0
          match rop with
          | .max =>
            acc := if first then rawV else (if rawV >= acc then rawV else acc)
          | .min =>
            acc := if first then rawV else (if rawV <= acc then rawV else acc)
          | .l1 => acc := acc + Float.abs rawV
          | .sumSquare | .l2 | .rsqrtSumSquare | .rsqrtMeanSquare => acc := acc + rawV * rawV
          | _ => acc := acc + rawV
          first := false
        let res := match rop with
          | .sum | .max | .min | .l1 | .sumSquare => acc
          | .mean => if redCount == 0 then 0.0 else acc / Float.ofNat redCount
          | .l2 => Float.sqrt (acc + eps)
          | .invSum => 1.0 / (acc + eps)
          | .rsqrtSumSquare => 1.0 / Float.sqrt (acc + eps)
          | .rsqrtMeanSquare =>
            let m := if redCount == 0 then 0.0 else acc / Float.ofNat redCount
            1.0 / Float.sqrt (m + eps)
        out := out.set! oIdx (roundV res)
      return out
    some { shape := outSh, data := fun idx => arr.getD idx.val 0.0 }
  | _, _ => none

private def evalCoreFullF64 (hwFp16 : Bool) (op : CoreOp) (ins : List (TensorVal Float)) (outTys : List TensorType) :
    Option (List (TensorVal Float)) :=
  match outTys with
  | [outTy] => (evalCoreFullF64Single hwFp16 op ins outTy).map (fun r => [r])
  | _ => none

private theorem evalCoreFullF64_len (hwFp16 : Bool) :
    ∀ op ins outTys outs, evalCoreFullF64 hwFp16 op ins outTys = some outs → outs.length = outTys.length := by
  intro op ins outTys outs h
  cases outTys with
  | nil => simp [evalCoreFullF64] at h
  | cons outTy rest =>
    cases rest with
    | nil =>
      simp only [evalCoreFullF64, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
    | cons _ _ => simp [evalCoreFullF64] at h

private def coreSemFullF64 (hwFp16 : Bool := false) : OpSemantics CoreOp Float :=
  mkCoreSemantics (evalCoreFullF64 hwFp16) (evalCoreFullF64_len hwFp16)

/-- Evaluate an arbitrary multi-input, multi-output `SSAGraph CoreOp` in float64 (or hardware fp16+LUT). -/
private def evalCoreMultiF64 (g : SSAGraph CoreOp) (inArrays : Array (Array Float)) (hwFp16 : Bool := false) :
    Except String (Array (Array Float × List Nat)) := do
  if g.inputs.size != inArrays.size then
    throw s!"evalCoreMultiF64: input count {inArrays.size} != graph inputs {g.inputs.size}"
  let mut env := Env.empty (α := Float)
  for i in [:g.inputs.size] do
    let (vid, nm, ty) := g.inputs[i]!
    let sh := ty.shape.toList
    let vals := inArrays[i]!
    if vals.size != shapeProd sh then
      throw s!"evalCoreMultiF64: input[{i}] '{nm}' size {vals.size} != shapeProd {sh}={shapeProd sh}"
    let t : TensorVal Float := { shape := sh, data := fun idx => vals.getD idx.val 0.0 }
    env := Env.set env vid t
  match evalGraphOutputs (coreSemFullF64 hwFp16) g env with
  | none => throw "evalCoreMultiF64: evalGraphOutputs returned none"
  | some outs =>
    let mut res : Array (Array Float × List Nat) := Array.mkEmpty outs.length
    for outT in outs do
      let n := shapeProd outT.shape
      let arr := Array.ofFn (n := n) fun i => outT.data i
      res := res.push (arr, outT.shape)
    pure res

/-- Round every element of `xs` through IEEE-754 binary16 so input quantization matches the HWX surface. -/
private def roundArrF16 (xs : Array Float) : Array Float :=
  xs.map fun x => f16ToFloat (floatToF16CanonicalZero x)

/-- Compare two float arrays using `|got - ref| <= atol + rtol * |ref|`. -/
private def assertCloseArr (got ref : Array Float) (atol rtol : Float) (ctx : String) :
    Except String Unit := do
  if got.size != ref.size then
    throw s!"{ctx}: element count mismatch got={got.size} != ref={ref.size}"
  let mut maxAbs := 0.0
  let mut worstIdx := 0
  let mut worstGot := 0.0
  let mut worstRef := 0.0
  let mut firstFail := ""
  for i in [:got.size] do
    let g := got[i]!
    let r := ref[i]!
    if g.isNaN || g.isInf || r.isNaN || r.isInf then
      throw s!"{ctx}: non-finite mismatch at idx={i} got={g} ref={r}"
    let d := Float.abs (g - r)
    if d > maxAbs then
      maxAbs := d; worstIdx := i; worstGot := g; worstRef := r
    if d > atol + rtol * Float.abs r && firstFail.isEmpty then
      firstFail := s!"firstFail idx={i} (got={g}, ref={r}, diff={d}, bound={atol + rtol * Float.abs r})"
  if !firstFail.isEmpty then
    throw s!"{ctx}: {firstFail}; maxAbs={maxAbs} at idx={worstIdx} (got={worstGot}, ref={worstRef}) [atol={atol}, rtol={rtol}]"

/-- Compile an ONNX model, execute the emitted `.hwx` binary directly through `AneMachine.execHwxBytesWithStats`,
    unpack all logical outputs, and assert numerical closeness against `evalCoreMultiF64` (or an explicit reference). -/
private def runOnnxSimAndCheck
    (model : OnnxModel) (opts : LowerOptions)
    (rawInputs : Array (Array Float))
    (atol rtol : Float) (ctx : String)
    (refOverride? : Option (Array (Array Float)) := none)
    (hwFp16Ref : Bool := false) :
    Except String (CompiledOnnx × SimResult) := do
  let co ← compileOnnx model opts
  let _ ← verifyCompiledOnnx co
  let inSurfs := co.compiled.info.surfaces.filter (fun s => s.direction == .input)
  if inSurfs.size != rawInputs.size then
    throw s!"{ctx}: HWX input surface count {inSurfs.size} != {rawInputs.size}"
  let mut inBytes : Array ByteArray := Array.mkEmpty rawInputs.size
  let mut f16Inputs : Array (Array Float) := Array.mkEmpty rawInputs.size
  for i in [:rawInputs.size] do
    let s := inSurfs[i]!
    let f16In := roundArrF16 rawInputs[i]!
    f16Inputs := f16Inputs.push f16In
    let packed ← packFp16Surface4D s.n.toNat s.channels.toNat s.height.toNat s.width.toNat f16In
    inBytes := inBytes.push packed
  let simRes ← execHwxBytesWithStats co.compiled.hwx inBytes
  if simRes.outputs.size != 1 then
    throw s!"{ctx}: expected 1 ABI v3 output surface, got {simRes.outputs.size}"
  let outSurfBytes := simRes.outputs[0]!
  let refs : Array (Array Float) ← match refOverride? with
    | some rs => pure rs
    | none =>
      let evals ← evalCoreMultiF64 co.lowered.coreGraph f16Inputs hwFp16Ref
      pure (evals.map Prod.fst)
  if co.machineProgram.outputs.size > 1 then
    if co.machineProgram.outputs.size != refs.size then
      throw s!"{ctx}: logical output count {co.machineProgram.outputs.size} != ref count {refs.size}"
    for oi in [:co.machineProgram.outputs.size] do
      let slot := co.machineProgram.outputs[oi]!
      let slice := outSurfBytes.extract slot.byteOffset (slot.byteOffset + slot.byteSize)
      let got ← unpackFp16Surface4D slot.shape.n slot.shape.c slot.shape.h slot.shape.w slice
      assertCloseArr got refs[oi]! atol rtol s!"{ctx} out[{oi}]({slot.name})"
  else
    let outSurfs := co.compiled.info.surfaces.filter (fun s => s.direction == .output)
    let os := outSurfs[0]!
    let got ← unpackFp16Surface4D os.n.toNat os.channels.toNat os.height.toNat os.width.toNat outSurfBytes
    assertCloseArr got refs[0]! atol rtol s!"{ctx} out[0]"
  pure (co, simRes)

def runC5cSimTests (_parallel : Bool := true) : IO (Array TestResult) := do
  let mut results : Array TestResult := #[]

  -- 1. conv1x1 (fp16, int8, int4, pal4) + bias + ReLU on H16 & H17
  results := results.push (checkOk "c5c sim conv1x1: fp16, int8, int4, pal4 + bias + ReLU match evalCore on H16 & H17" (do
    let cin := 16; let cout := 16; let h := 4; let w := 8
    let xVals := C4Tests.mkNonUniformF32 (cin * h * w) 0.125 11
    let wVals := C4Tests.mkNonUniformF32 (cout * cin) 0.08 17
    let bVals := C4Tests.mkNonUniformF32 cout 0.1 23
    let gb := pbGraph "c5c_conv1x1" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w" #[cout, cin, 1, 1] wVals, pbF32Tensor "b" #[cout] bVals]
      #[pbNode "Conv" "c" #["x", "w", "b"] #["h0"], pbNode "Relu" "r" #["h0"] #["y"]]
    let m ← parseOnnx (pbWrapModel 17 gb)
    for tgt in #[Target.h16, Target.h17] do
      let (_, sFp16) ← runOnnxSimAndCheck m { target := tgt } #[xVals] 5e-3 5e-3 s!"conv1x1 fp16 {tgt.name}"
      if sFp16.stats.neConvTasks == 0 then throw s!"{tgt.name} fp16: expected neConvTasks > 0"
      for qFmt in #[QuantFormat.int8, QuantFormat.int4, QuantFormat.pal 4] do
        let (_, sQ) ← runOnnxSimAndCheck m { target := tgt, quantize := some qFmt } #[xVals] 1e-2 1e-2 s!"conv1x1 {qFmt.name} {tgt.name}"
        if sQ.stats.neConvTasks == 0 then throw s!"{tgt.name} {qFmt.name}: expected neConvTasks > 0"
  ))

  -- 2. conv3x3 dense (s=1, s=2) & depthwise on H16 & H17
  results := results.push (checkOk "c5c sim conv3x3: dense (s=1, s=2) & depthwise + bias + ReLU match evalCore on H16 & H17" (do
    let cin := 16; let cout := 16; let h := 8; let w := 16
    let xVals := C4Tests.mkNonUniformF32 (cin * h * w) 0.1 3
    let wDense := C4Tests.mkNonUniformF32 (cout * cin * 9) 0.04 5
    let wDw := C4Tests.mkNonUniformF32 (cout * 1 * 9) 0.1 7
    let bVals := C4Tests.mkNonUniformF32 cout 0.05 9
    let gS1 := pbGraph "c5c_c3_s1" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w" #[cout, cin, 3, 3] wDense, pbF32Tensor "b" #[cout] bVals]
      #[pbNode "Conv" "c" #["x", "w", "b"] #["h0"] #[pbAttrInts "pads" #[1, 1, 1, 1]],
        pbNode "Relu" "r" #["h0"] #["y"]]
    let mS1 ← parseOnnx (pbWrapModel 17 gS1)
    let gS2 := pbGraph "c5c_c3_s2" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h / 2, w / 2]]
      #[pbF32Tensor "w" #[cout, cin, 3, 3] wDense, pbF32Tensor "b" #[cout] bVals]
      #[pbNode "Conv" "c" #["x", "w", "b"] #["h0"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "strides" #[2, 2]],
        pbNode "Relu" "r" #["h0"] #["y"]]
    let mS2 ← parseOnnx (pbWrapModel 17 gS2)
    let gDw := pbGraph "c5c_c3_dw" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w" #[cout, 1, 3, 3] wDw, pbF32Tensor "b" #[cout] bVals]
      #[pbNode "Conv" "c" #["x", "w", "b"] #["h0"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "group" cin],
        pbNode "Relu" "r" #["h0"] #["y"]]
    let mDw ← parseOnnx (pbWrapModel 17 gDw)
    for tgt in #[Target.h16, Target.h17] do
      let (_, s1) ← runOnnxSimAndCheck mS1 { target := tgt } #[xVals] 1e-2 1e-2 s!"conv3x3 dense s=1 {tgt.name}"
      let (_, s2) ← runOnnxSimAndCheck mS2 { target := tgt } #[xVals] 1e-2 1e-2 s!"conv3x3 dense s=2 {tgt.name}"
      let (_, s3) ← runOnnxSimAndCheck mDw { target := tgt } #[xVals] 1e-2 1e-2 s!"conv3x3 depthwise {tgt.name}"
      if s1.stats.neConvTasks == 0 || s2.stats.neConvTasks == 0 || s3.stats.neConvTasks == 0 then
        throw s!"{tgt.name}: expected neConvTasks > 0 for all conv3x3 variants"
  ))

  -- 3. neAct LUT activations (gelu, silu, sigmoid, tanh, rsqrt, exp, relu6) on H16 & H17
  results := results.push (checkOk "c5c sim neAct LUT: gelu, silu, sigmoid, tanh, rsqrt, exp, relu6 match reference on H16 & H17" (do
    let c := 8; let h := 4; let w := 16
    let n := c * h * w
    let xSigned := roundArrF16 (Array.ofFn (n := n) fun i => (Float.ofNat (i.val % 65) - 32.0) * 0.125)
    let xPos := roundArrF16 (Array.ofFn (n := n) fun i => 0.25 + Float.ofNat (i.val % 48) * 0.125)
    let xRelu6 := roundArrF16 (Array.ofFn (n := n) fun i => (Float.ofNat (i.val % 80) - 16.0) * 0.125)
    let lutCases : Array (LutSpec × Array Float × Float × Float) := #[
      (.gelu, xSigned, 1.5e-2, 1.5e-2),
      (.silu, xSigned, 1.5e-2, 1.5e-2),
      (.sigmoid, xSigned, 1e-2, 1e-2),
      (.tanh, xSigned, 1e-2, 1e-2),
      (.rsqrt 0.0, xPos, 1.5e-2, 1.5e-2),
      (.exp, xSigned, 2e-2, 2e-2),
      (.relu6, xRelu6, 5e-3, 5e-3)
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (spec, xs, atol, rtol) in lutCases do
        let compiled ← compileNeAct tgt (.lut spec) c h w
        let inBytes ← packFp16Surface4D 1 c h w xs
        let simRes ← execHwxBytesWithStats compiled.hwx #[inBytes]
        if simRes.stats.neActTasks != 1 then
          throw s!"{tgt.name} {spec.name}: expected neActTasks=1, got {simRes.stats.neActTasks}"
        let got ← unpackFp16Surface4D 1 c h w simRes.outputs[0]!
        let ref := xs.map (evalLutMathF64 spec)
        assertCloseArr got ref atol rtol s!"neAct {spec.name} {tgt.name}"
  ))

  -- 4. pe unary/binary/broadcast, pool (max, avg), reduce (sum, mean, rsqrt_mean_square) on H16 & H17
  results := results.push (checkOk "c5c sim pe/pool/reduce: unary, binary+broadcast, max/avg pool, sum/mean/rsqrt_mean_square on H16 & H17" (do
    let c := 8; let h := 6; let w := 16
    let xVals := C4Tests.mkNonUniformF32 (c * h * w) 0.2 31
    let yVals := C4Tests.mkNonUniformF32 (c * h * w) 0.15 37
    let bChan := C4Tests.mkNonUniformF32 c 0.25 41
    let bWidth := C4Tests.mkNonUniformF32 w 0.2 43
    -- 4a. PE unary + binary + 4D broadcast chain: ((|x| * y) + b_chan) - b_width
    let gPe := pbGraph "c5c_pe_chain"
      #[pbVI "x" #[1, c, h, w], pbVI "y" #[1, c, h, w]] #[pbVI "out" #[1, c, h, w]]
      #[pbF32Tensor "bc" #[1, c, 1, 1] bChan, pbF32Tensor "bw" #[1, 1, 1, w] bWidth]
      #[
        pbNode "Abs" "a0" #["x"] #["xa"],
        pbNode "Mul" "m0" #["xa", "y"] #["xy"],
        pbNode "Add" "add_bc" #["xy", "bc"] #["t1"],
        pbNode "Sub" "sub_bw" #["t1", "bw"] #["out"]
      ]
    let mPe ← parseOnnx (pbWrapModel 17 gPe)
    -- 4b. MaxPool & AveragePool (excludePad=true and false)
    let gMaxP := pbGraph "c5c_maxp" #[pbVI "x" #[1, c, h, w]] #[pbVI "out" #[1, c, h / 2, w / 2]] #[]
      #[pbNode "MaxPool" "mp" #["x"] #["out"] #[pbAttrInts "kernel_shape" #[2, 2], pbAttrInts "strides" #[2, 2]]]
    let mMaxP ← parseOnnx (pbWrapModel 17 gMaxP)
    let gAvgP := pbGraph "c5c_avgp" #[pbVI "x" #[1, c, h, w]] #[pbVI "out" #[1, c, h, w]] #[]
      #[pbNode "AveragePool" "ap" #["x"] #["out"] #[
        pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1],
        pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 0
      ]]
    let mAvgP ← parseOnnx (pbWrapModel 17 gAvgP)
    -- 4c. ReduceSum, ReduceMean, and opset-23 RMSNormalization (uses rsqrt_mean_square!)
    let gRedSum := pbGraph "c5c_rsum" #[pbVI "x" #[1, c, h, w]] #[pbVI "out" #[1, c, 1, 1]]
      #[pbI64Tensor "ax" #[2] #[2, 3]]
      #[pbNode "ReduceSum" "rs" #["x", "ax"] #["out"] #[pbAttrInt "keepdims" 1]]
    let mRedSum ← parseOnnx (pbWrapModel 17 gRedSum)
    let gRedMean := pbGraph "c5c_rmean" #[pbVI "x" #[1, c, h, w]] #[pbVI "out" #[1, c, 1, 1]]
      #[pbI64Tensor "ax" #[2] #[2, 3]]
      #[pbNode "ReduceMean" "rm" #["x", "ax"] #["out"] #[pbAttrInt "keepdims" 1]]
    let mRedMean ← parseOnnx (pbWrapModel 17 gRedMean)
    let wScale := Array.ofFn (n := 32) fun i => 0.7 + Float.ofNat (i.val % 5) * 0.1
    let xRms := C4Tests.mkNonUniformF32 (8 * 32) 0.25 47
    let gRms := pbGraph "c5c_rms" #[pbVI "x" #[1, 8, 1, 32]] #[pbVI "out" #[1, 8, 1, 32]]
      #[pbF32Tensor "sc" #[32] wScale]
      #[pbNode "RMSNormalization" "rn" #["x", "sc"] #["out"] #[pbAttrInt "axis" (-1), pbAttrFloat "epsilon" 1e-5]]
    let mRms ← parseOnnx (pbWrapModel 23 gRms)
    for tgt in #[Target.h16, Target.h17] do
      let (_, sPe) ← runOnnxSimAndCheck mPe { target := tgt } #[xVals, yVals] 1e-2 1e-2 s!"pe chain {tgt.name}"
      if sPe.stats.peOpTasks < 3 then throw s!"{tgt.name} pe: expected >=3 peOpTasks, got {sPe.stats.peOpTasks}"
      let (_, sMp) ← runOnnxSimAndCheck mMaxP { target := tgt } #[xVals] 5e-3 5e-3 s!"maxpool {tgt.name}"
      if sMp.stats.pePoolTasks + sMp.stats.nePoolTasks == 0 then throw s!"{tgt.name} maxpool: expected pool task"
      let (_, sAp) ← runOnnxSimAndCheck mAvgP { target := tgt } #[xVals] 1e-2 1e-2 s!"avgpool {tgt.name}"
      if sAp.stats.pePoolTasks + sAp.stats.nePoolTasks == 0 then throw s!"{tgt.name} avgpool: expected pool task"
      let (_, sRs) ← runOnnxSimAndCheck mRedSum { target := tgt } #[xVals] 2e-2 1e-2 s!"reduce_sum {tgt.name}"
      if sRs.stats.peReduceTasks == 0 then throw s!"{tgt.name} reduce_sum: expected peReduceTasks > 0"
      let (_, sRm) ← runOnnxSimAndCheck mRedMean { target := tgt } #[xVals] 1e-2 1e-2 s!"reduce_mean {tgt.name}"
      if sRm.stats.peReduceTasks == 0 then throw s!"{tgt.name} reduce_mean: expected peReduceTasks > 0"
      let (_, sRn) ← runOnnxSimAndCheck mRms { target := tgt } #[xRms] 2e-2 2e-2 s!"rmsnorm {tgt.name}"
      if sRn.stats.peReduceTasks == 0 then throw s!"{tgt.name} rmsnorm: expected peReduceTasks > 0"
  ))

  -- 5. neMatmul: single-head, batched multi-head (M=24 > 16), scale, transposeB on H16 & H17
  results := results.push (checkOk "c5c sim neMatmul: single-head, batched multi-head M=24>16, scale, transposeB on H16 & H17" (do
    -- 5a. Single-head [1, 1, 8, 16] x [1, 1, 16, 12]
    let a1 := C4Tests.mkNonUniformF32 (8 * 16) 0.125 53
    let b1 := C4Tests.mkNonUniformF32 (16 * 12) 0.125 59
    let g1 := pbGraph "c5c_mm1"
      #[pbVI "a" #[1, 1, 8, 16], pbVI "b" #[1, 1, 16, 12]] #[pbVI "y" #[1, 1, 8, 12]] #[]
      #[pbNode "MatMul" "mm" #["a", "b"] #["y"]]
    let m1 ← parseOnnx (pbWrapModel 17 g1)
    -- 5b. Batched multi-head M=24 > 16: [1, 4, 24, 16] x [1, 4, 16, 8] (exercises M-tiling + head-major matmul_join!)
    let a2 := C4Tests.mkNonUniformF32 (4 * 24 * 16) 0.1 61
    let b2 := C4Tests.mkNonUniformF32 (4 * 16 * 8) 0.1 67
    let g2 := pbGraph "c5c_mm_m24"
      #[pbVI "a" #[1, 4, 24, 16], pbVI "b" #[1, 4, 16, 8]] #[pbVI "y" #[1, 4, 24, 8]] #[]
      #[pbNode "MatMul" "mm" #["a", "b"] #["y"]]
    let m2 ← parseOnnx (pbWrapModel 17 g2)
    -- 5c. Scaled + transposeB: [1, 2, 8, 16] x ([1, 2, 12, 16]^T) * 0.25
    let a3 := C4Tests.mkNonUniformF32 (2 * 8 * 16) 0.125 71
    let b3 := C4Tests.mkNonUniformF32 (2 * 12 * 16) 0.125 73
    let g3 := pbGraph "c5c_mm_trb_sc"
      #[pbVI "a" #[1, 2, 8, 16], pbVI "b" #[1, 2, 12, 16]] #[pbVI "y" #[1, 2, 8, 12]]
      #[pbF32Tensor "sc" #[] #[0.25]]
      #[
        pbNode "Transpose" "tb" #["b"] #["bt"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
        pbNode "MatMul" "mm" #["a", "bt"] #["mm0"],
        pbNode "Mul" "mul_sc" #["mm0", "sc"] #["y"]
      ]
    let m3 ← parseOnnx (pbWrapModel 17 g3)
    for tgt in #[Target.h16, Target.h17] do
      let (_, s1) ← runOnnxSimAndCheck m1 { target := tgt } #[a1, b1] 1e-2 1e-2 s!"matmul single {tgt.name}"
      let (_, s2) ← runOnnxSimAndCheck m2 { target := tgt } #[a2, b2] 1e-2 1e-2 s!"matmul multi M=24 {tgt.name}"
      let (_, s3) ← runOnnxSimAndCheck m3 { target := tgt } #[a3, b3] 1e-2 1e-2 s!"matmul trB+scale {tgt.name}"
      if s1.stats.neMatmulTasks == 0 || s2.stats.neMatmulTasks < 2 || s3.stats.neMatmulTasks == 0 then
        throw s!"{tgt.name}: unexpected neMatmulTasks ({s1.stats.neMatmulTasks}, {s2.stats.neMatmulTasks}, {s3.stats.neMatmulTasks})"
  ))

  -- 6. dmaView: Transpose (W-preserving & T-mode), Slice, Concat (bit-exact fp16!) on H16 & H17
  results := results.push (checkOk "c5c sim dmaView: Transpose (W-preserving & T-mode), Slice, Concat exact on H16 & H17" (do
    let x1 := C4Tests.mkNonUniformF32 (4 * 6 * 16) 0.25 79
    -- W-preserving transpose [0, 2, 1, 3]
    let gTrW := pbGraph "c5c_tr_w" #[pbVI "x" #[1, 4, 6, 16]] #[pbVI "y" #[1, 6, 4, 16]] #[]
      #[pbNode "Transpose" "tr" #["x"] #["y"] #[pbAttrInts "perm" #[0, 2, 1, 3]]]
    let mTrW ← parseOnnx (pbWrapModel 17 gTrW)
    -- T-mode transpose [0, 3, 2, 1] (C <-> W; satisfies kernel ane_hx_dma_tile C <= W)
    let xT := C4Tests.mkNonUniformF32 (8 * 4 * 16) 0.25 83
    let gTrT := pbGraph "c5c_tr_t" #[pbVI "x" #[1, 8, 4, 16]] #[pbVI "y" #[1, 16, 4, 8]] #[]
      #[pbNode "Transpose" "tr" #["x"] #["y"] #[pbAttrInts "perm" #[0, 3, 2, 1]]]
    let mTrT ← parseOnnx (pbWrapModel 17 gTrT)
    -- Slice with non-trivial starts/ends/steps (W-start 32 = 64B DMA-aligned)
    let xSl := C4Tests.mkNonUniformF32 (4 * 6 * 64) 0.25 85
    let gSl := pbGraph "c5c_sl" #[pbVI "x" #[1, 4, 6, 64]] #[pbVI "y" #[1, 2, 3, 16]]
      #[pbI64Tensor "st" #[4] #[0, 1, 1, 32], pbI64Tensor "en" #[4] #[1, 3, 6, 48],
        pbI64Tensor "ax" #[4] #[0, 1, 2, 3], pbI64Tensor "sp" #[4] #[1, 1, 2, 1]]
      #[pbNode "Slice" "sl" #["x", "st", "en", "ax", "sp"] #["y"]]
    let mSl ← parseOnnx (pbWrapModel 17 gSl)
    -- Concat along axis 1 (C) and axis 3 (W)
    let ca := C4Tests.mkNonUniformF32 (4 * 4 * 8) 0.25 89
    let cb := C4Tests.mkNonUniformF32 (6 * 4 * 8) 0.25 97
    let gCatC := pbGraph "c5c_catc"
      #[pbVI "a" #[1, 4, 4, 8], pbVI "b" #[1, 6, 4, 8]] #[pbVI "y" #[1, 10, 4, 8]] #[]
      #[pbNode "Concat" "cat" #["a", "b"] #["y"] #[pbAttrInt "axis" 1]]
    let mCatC ← parseOnnx (pbWrapModel 17 gCatC)
    let wa := C4Tests.mkNonUniformF32 (4 * 4 * 32) 0.25 101
    let wb := C4Tests.mkNonUniformF32 (4 * 4 * 32) 0.25 103
    let gCatW := pbGraph "c5c_catw"
      #[pbVI "a" #[1, 4, 4, 32], pbVI "b" #[1, 4, 4, 32]] #[pbVI "y" #[1, 4, 4, 64]] #[]
      #[pbNode "Concat" "cat" #["a", "b"] #["y"] #[pbAttrInt "axis" 3]]
    let mCatW ← parseOnnx (pbWrapModel 17 gCatW)
    for tgt in #[Target.h16, Target.h17] do
      let (_, sW) ← runOnnxSimAndCheck mTrW { target := tgt } #[x1] 0.0 0.0 s!"transpose W {tgt.name}"
      let (_, sT) ← runOnnxSimAndCheck mTrT { target := tgt } #[xT] 0.0 0.0 s!"transpose T {tgt.name}"
      let (_, sS) ← runOnnxSimAndCheck mSl { target := tgt } #[xSl] 0.0 0.0 s!"slice {tgt.name}"
      let (_, sCC) ← runOnnxSimAndCheck mCatC { target := tgt } #[ca, cb] 0.0 0.0 s!"concat C {tgt.name}"
      let (_, sCW) ← runOnnxSimAndCheck mCatW { target := tgt } #[wa, wb] 0.0 0.0 s!"concat W {tgt.name}"
      if sW.stats.neViewTasks == 0 || sT.stats.neViewTasks == 0 || sS.stats.neViewTasks == 0 ||
         sCC.stats.neViewTasks == 0 || sCW.stats.neViewTasks == 0 then
        throw s!"{tgt.name}: expected neViewTasks > 0 for all dmaView tests"
  ))

  -- 7. Multi-layer rolling L2 cascade (stripCount > 1, 0 B scratch) on H16 & H17
  results := results.push (checkOk "c5c sim rolling L2 cascade: 4-layer 3x3 stack (stripCount > 1, 0 B scratch) matches evalCore on H16 & H17" (do
    let c := 8; let h := 24; let w := 16
    let xVals := C4Tests.mkNonUniformF32 (c * h * w) 0.125 107
    let mut inits : Array ProtoBuilder := #[]
    let mut nds : Array ProtoBuilder := #[]
    let mut cur := "x"
    for li in [:4] do
      let wn := s!"w{li}"; let bn := s!"b{li}"
      let cOut := s!"c{li}"; let rOut := if li == 3 then "y" else s!"r{li}"
      inits := inits.push (pbF32Tensor wn #[c, c, 3, 3] (C4Tests.mkNonUniformF32 (c * c * 9) 0.04 (li + 111)))
      inits := inits.push (pbF32Tensor bn #[c] (C4Tests.mkNonUniformF32 c 0.03 (li + 121)))
      nds := nds.push (pbNode "Conv" s!"conv_{li}" #[cur, wn, bn] #[cOut] #[pbAttrInts "pads" #[1, 1, 1, 1]])
      nds := nds.push (pbNode "Relu" s!"relu_{li}" #[cOut] #[rOut])
      cur := rOut
    let gb := pbGraph "c5c_rolling_l2" #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, h, w]] inits nds
    let m ← parseOnnx (pbWrapModel 17 gb)
    for tgt in #[Target.h16, Target.h17] do
      let (co, simRes) ← runOnnxSimAndCheck m { target := tgt, stripMode := .fixed 8 } #[xVals] 1.5e-2 1.5e-2 s!"rolling L2 {tgt.name}"
      if co.machineProgram.stripCount <= 1 then
        throw s!"{tgt.name}: expected stripCount > 1, got {co.machineProgram.stripCount}"
      if co.machineProgram.scratchBytes != 0 then
        throw s!"{tgt.name}: expected 0 B scratch in rolling L2 cascade, got {co.machineProgram.scratchBytes}"
      if simRes.stats.peakScratchBytes != 0 then
        throw s!"{tgt.name}: expected sim peakScratchBytes=0, got {simRes.stats.peakScratchBytes}"
      if simRes.stats.peakL2Bytes == 0 then
        throw s!"{tgt.name}: expected sim peakL2Bytes > 0"
  ))

  -- 8. Full 3-in 3-out KV-cache Llama GQA + RoPE + Causal Mask + SwiGLU + opset-23 RMSNorm decoder block
  --    (fp16 AND --quantize int4 AND --quantize pal4 on H16 & H17!)
  let (llmModel, llmSf) ← match C4Tests.buildKvCacheLlmDecoderModel with
    | .ok pair => pure pair
    | .error e =>
      results := results.push { name := "c5c sim llm decoder build", passed := false, detail := e }
      return results

  let xLlm := C4Tests.mkNonUniformF32 (128 * 8) 0.1 131
  let kLlm := C4Tests.mkNonUniformF32 (2 * 8 * 64) 0.08 137
  let vLlm := C4Tests.mkNonUniformF32 (2 * 8 * 64) 0.08 139

  for tgt in #[Target.h16, Target.h17] do
    results := results.push (checkOk s!"c5c sim llm decoder ({tgt.name}): 3-in 3-out KV-cache Llama block matches evalCore (fp16, int4, pal4)" (do
      -- fp16: tight match against hardware fp16+LUT evalCore across all 3 logical outputs (y, k_out, v_out)
      let (coFp16, simFp16) ← runOnnxSimAndCheck llmModel { target := tgt, safeTensors := some llmSf }
        #[xLlm, kLlm, vLlm] 5e-2 2e-2 s!"llm fp16 {tgt.name}" (hwFp16Ref := true)
      if coFp16.machineProgram.outputs.size != 3 then
        throw s!"{tgt.name} fp16: expected 3 logical outputs"
      if simFp16.stats.neConvTasks == 0 || simFp16.stats.neMatmulTasks < 2 ||
         simFp16.stats.peOpTasks == 0 || simFp16.stats.peReduceTasks == 0 || simFp16.stats.neViewTasks == 0 then
        throw s!"{tgt.name} fp16: expected all 5 engine families active, got {repr simFp16.stats}"

      -- --quantize int4: matches hardware fp16+LUT quantized coreGraph evalCore (fp16-encoded per-lane scales)
      let (_, simInt4) ← runOnnxSimAndCheck llmModel { target := tgt, safeTensors := some llmSf, quantize := some .int4 }
        #[xLlm, kLlm, vLlm] 0.15 2e-2 s!"llm int4 {tgt.name}" (hwFp16Ref := true)
      if simInt4.stats.neMatmulTasks < 2 then
        throw s!"{tgt.name} int4: expected >= 2 neMatmulTasks"

      -- --quantize pal4: matches hardware fp16+LUT palettized coreGraph evalCore
      let (_, simPal4) ← runOnnxSimAndCheck llmModel { target := tgt, safeTensors := some llmSf, quantize := some (.pal 4) }
        #[xLlm, kLlm, vLlm] 0.15 2e-2 s!"llm pal4 {tgt.name}" (hwFp16Ref := true)
      if simPal4.stats.neMatmulTasks < 2 then
        throw s!"{tgt.name} pal4: expected >= 2 neMatmulTasks"
    ))

  -- 9. Negative tamper tests: tampered S5 hazard bits (bits 2,3,5,22), L2 handoffNe clearing,
  --    OOB DMA offset, OOB L2 base, single-task resIsL2=true all trap cleanly
  results := results.push (checkOk "c5c sim neg traps: tampered S5 hazard/handoffNe, OOB DMA/L2, and single-task resIsL2 trap cleanly" (do
    let cin := 8; let cout := 8; let h := 4; let w := 8
    let xVals := C4Tests.mkNonUniformF32 (cin * h * w) 0.1 149
    let inBytes ← packFp16Surface4D 1 cin h w xVals
    let w1 := C4Tests.mkNonUniformF32 (cout * cin) 0.1 151
    -- NE (Conv) -> PE (Abs) cross-engine L2 producer/consumer so clearing waitNe5/handoffNe breaks S5 ordering!
    let gb := pbGraph "c5c_neg_ne_pe" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w1" #[cout, cin, 1, 1] w1]
      #[pbNode "Conv" "c1" #["x", "w1"] #["h1"], pbNode "Abs" "p1" #["h1"] #["y"]]
    let m ← parseOnnx (pbWrapModel 17 gb)
    let co ← compileOnnx m { target := .h17 }
    let hwx := co.compiled.hwx
    let info := co.compiled.info
    -- Sanity: untampered executes cleanly
    let _ ← execHwxBytes hwx #[inBytes]

    -- 9a. Clear real portCfgMultiLayout sync bits: handoffNe(2), handoffPe(3), waitNe5(5), waitPe22(22)
    let offSrc1Cfg ← findM5aTaskRegOffset hwx info 1 regSrc1Cfg
    let origCfg ← readU32LE hwx offSrc1Cfg
    let syncMask : UInt32 := ((1 : UInt32) <<< 2) ||| ((1 : UInt32) <<< 3) ||| ((1 : UInt32) <<< 5) ||| ((1 : UInt32) <<< 22)
    let badCfg := origCfg &&& (~~~syncMask)
    let badHazHwx ← putU32LE hwx offSrc1Cfg badCfg
    match execHwxBytes badHazHwx #[inBytes] with
    | .ok _ => throw "expected S5 hazard trap after clearing task 1 bits 2,3,5,22, but execution succeeded"
    | .error e =>
      if (e.splitOn "trap (S5").length <= 1 then
        throw s!"expected S5 hazard trap error, got: {e}"

    -- 9a-bis. Dedicated L2 handoffNe (bit 2) clearing test when waitNe5 (bit 5) is 0:
    -- Move task 1's resStage to disjoint L2 offset 0x4000 so ONLY resL2 -> src1L2 RAW depends on handoffNe!
    let offResBase1 ← findM5aTaskRegOffset hwx info 1 regResBase
    let disjHwx ← putU32LE hwx offResBase1 0x4000
    let onlyHandoffNeCfg := (origCfg &&& (~~~((1 : UInt32) <<< 5))) ||| ((1 : UInt32) <<< 2)
    let withHandoffHwx ← putU32LE disjHwx offSrc1Cfg onlyHandoffNeCfg
    let _ ← execHwxBytes withHandoffHwx #[inBytes]
    let clearedHandoffHwx ← putU32LE disjHwx offSrc1Cfg (onlyHandoffNeCfg &&& (~~~((1 : UInt32) <<< 2)))
    match execHwxBytes clearedHandoffHwx #[inBytes] with
    | .ok _ => throw "expected S5 hazard trap after clearing L2 handoffNe bit 2, but execution succeeded"
    | .error e =>
      if (e.splitOn "trap (S5").length <= 1 then
        throw s!"expected S5 hazard trap error after clearing handoffNe, got: {e}"

    -- 9b. Tamper task 1's resBaseLo to exceed output surface capacity (OOB DMA trap!)
    let offResLo ← findM5aTaskRegOffset hwx info 1 regResBaseLo
    let badDmaHwx ← putU32LE hwx offResLo 0x00100000
    match execHwxBytes badDmaHwx #[inBytes] with
    | .ok _ => throw "expected OOB DMA trap after setting resBaseLo=0x100000, but execution succeeded"
    | .error e =>
      if (e.splitOn "OOB").length <= 1 then
        throw s!"expected OOB DMA trap error, got: {e}"

    -- 9c. Tamper task 0's resBase to >= 2 MiB (OOB L2 SRAM trap!)
    let offL2Base ← findM5aTaskRegOffset hwx info 0 regResBase
    let badL2Hwx ← putU32LE hwx offL2Base 0x00200000
    match execHwxBytes badL2Hwx #[inBytes] with
    | .ok _ => throw "expected OOB L2 trap after setting resBase=2MiB, but execution succeeded"
    | .error e =>
      if (e.splitOn "L2").length <= 1 then
        throw s!"expected OOB L2 trap error, got: {e}"

    -- 9d. Single-task HWX tampered to set resIsL2=true (mode=0) MUST trap!
    let g1 := pbGraph "c5c_neg_single" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w1" #[cout, cin, 1, 1] w1]
      #[pbNode "Conv" "c1" #["x", "w1"] #["y"]]
    let m1 ← parseOnnx (pbWrapModel 17 g1)
    let co1 ← compileOnnx m1 { target := .h17 }
    let offResCfg1 ← findM5aTaskRegOffset co1.compiled.hwx co1.compiled.info 0 regResCfg
    let origResCfg1 ← readU32LE co1.compiled.hwx offResCfg1
    let badResCfg1 := origResCfg1 &&& (~~~(0x0000000b : UInt32)) -- clear mode[1:0] -> 0 (L2) and direct[3] -> 0
    let badSingleL2Hwx ← putU32LE co1.compiled.hwx offResCfg1 badResCfg1
    match execHwxBytes badSingleL2Hwx #[inBytes] with
    | .ok _ => throw "expected single-task final-task L2 write trap, but execution succeeded"
    | .error e =>
      if (e.splitOn "L2").length <= 1 then
        throw s!"expected final-task L2 write trap, got: {e}"
  ))

  -- 10. Regression tests for Blockers #1–#4
  results := results.push (checkOk "c5c sim reg B1+B2: L2 shared-source Add(h,h)/Mul(h,h) and DRAM-spilled peReduce(w) C>1,H>1 pass on H16 & H17" (do
    let c := 8; let h := 4; let w := 8
    let xVals := C4Tests.mkNonUniformF32 (c * h * w) 0.125 163
    let wVals := C4Tests.mkNonUniformF32 (c * c) 0.08 167
    -- B1: Conv -> L2 buffer `h` -> Add(h, h) and Mul(h, h) (both src1L2 & src2L2 alias same L2 buffer!)
    let gAddSelf := pbGraph "c5c_b1_add_self" #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, h, w]]
      #[pbF32Tensor "w" #[c, c, 1, 1] wVals]
      #[pbNode "Conv" "c0" #["x", "w"] #["h0"], pbNode "Add" "a0" #["h0", "h0"] #["y"]]
    let mAddSelf ← parseOnnx (pbWrapModel 17 gAddSelf)
    let gMulSelf := pbGraph "c5c_b1_mul_self" #[pbVI "x" #[1, c, h, w]] #[pbVI "y" #[1, c, h, w]]
      #[pbF32Tensor "w" #[c, c, 1, 1] wVals]
      #[pbNode "Conv" "c0" #["x", "w"] #["h0"], pbNode "Mul" "m0" #["h0", "h0"] #["y"]]
    let mMulSelf ← parseOnnx (pbWrapModel 17 gMulSelf)

    -- B2: DRAM-spilled peReduce along W with C > 1, H > 1 feeding downstream PE broadcast Add!
    let gRedDram := pbGraph "c5c_b2_red_dram" #[pbVI "x" #[1, 4, 4, 8]] #[pbVI "y" #[1, 4, 4, 8]]
      #[pbI64Tensor "ax" #[1] #[3]]
      #[
        pbNode "ReduceMean" "rm" #["x", "ax"] #["r0"] #[pbAttrInt "keepdims" 1],
        pbNode "Add" "add0" #["x", "r0"] #["y"]
      ]
    let mRedDram ← parseOnnx (pbWrapModel 17 gRedDram)
    let xRed := C4Tests.mkNonUniformF32 (4 * 4 * 8) 0.15 173

    for tgt in #[Target.h16, Target.h17] do
      let _ ← runOnnxSimAndCheck mAddSelf { target := tgt, placement := .l2 } #[xVals] 5e-3 5e-3 s!"B1 Add(h,h) {tgt.name}"
      let _ ← runOnnxSimAndCheck mMulSelf { target := tgt, placement := .l2 } #[xVals] 5e-3 5e-3 s!"B1 Mul(h,h) {tgt.name}"
      let (_, sRed) ← runOnnxSimAndCheck mRedDram { target := tgt, placement := .dram } #[xRed] 1e-2 1e-2 s!"B2 peReduce(w) dram {tgt.name}"
      if sRed.stats.peReduceTasks == 0 || sRed.stats.peakScratchBytes == 0 then
        throw s!"{tgt.name} B2: expected DRAM-spilled peReduce (peReduceTasks={sRed.stats.peReduceTasks}, peakScratch={sRed.stats.peakScratchBytes})"
  ))

  results := results.push (checkOk "c5c sim reg B3+B4: truncated __KERN_0 chunkSize (fp16/sparse/quant) & tampered matmul chunkOffset/stride trap" (do
    let cin := 8; let cout := 8; let h := 6; let w := 8
    let xVals := C4Tests.mkNonUniformF32 (cin * h * w) 0.1 179
    let inBytes ← packFp16Surface4D 1 cin h w xVals
    let w1x1 := C4Tests.mkNonUniformF32 (cout * cin) 0.08 181
    let w3x3 := C4Tests.mkNonUniformF32 (cout * cin * 9) 0.05 191

    -- B3a: Truncated fp16 conv1x1 chunkSize (slot 0 needs >= 16B for cin=8, so 4B truncates)
    let gFp16 := pbGraph "c5c_b3_fp16" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w" #[cout, cin, 1, 1] w1x1] #[pbNode "Conv" "c" #["x", "w"] #["y"]]
    let coFp16 ← compileOnnx (← parseOnnx (pbWrapModel 17 gFp16)) { target := .h17 }
    let offSzFp16 ← findM5aTaskRegOffset coFp16.compiled.hwx coFp16.compiled.info 0 (regChunkSize 0)
    let badFp16 ← putU32LE coFp16.compiled.hwx offSzFp16 4
    match execHwxBytes badFp16 #[inBytes] with
    | .ok _ => throw "B3a: expected kernel chunk OOB trap on truncated fp16 chunkSize"
    | .error e => if (e.splitOn "chunk OOB").length <= 1 then throw s!"B3a: unexpected error: {e}"

    -- B3b: Truncated sparse stride-2 conv3x3 chunkSize
    let gSp := pbGraph "c5c_b3_sparse" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h / 2, w / 2]]
      #[pbF32Tensor "w" #[cout, cin, 3, 3] w3x3]
      #[pbNode "Conv" "c" #["x", "w"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "strides" #[2, 2]]]
    let coSp ← compileOnnx (← parseOnnx (pbWrapModel 17 gSp)) { target := .h17 }
    let offSzSp ← findM5aTaskRegOffset coSp.compiled.hwx coSp.compiled.info 0 (regChunkSize 0)
    let badSp ← putU32LE coSp.compiled.hwx offSzSp 4
    match execHwxBytes badSp #[inBytes] with
    | .ok _ => throw "B3b: expected trap on truncated sparse chunkSize"
    | .error _ => pure ()

    -- B3c: Truncated int4 & pal4 quantized conv1x1 chunkSize
    for qFmt in #[QuantFormat.int4, QuantFormat.pal 4] do
      let coQ ← compileOnnx (← parseOnnx (pbWrapModel 17 gFp16)) { target := .h17, quantize := some qFmt }
      let offSzQ ← findM5aTaskRegOffset coQ.compiled.hwx coQ.compiled.info 0 (regChunkSize 0)
      let badQ ← putU32LE coQ.compiled.hwx offSzQ 4
      match execHwxBytes badQ #[inBytes] with
      | .ok _ => throw s!"B3c ({qFmt.name}): expected kernel chunk OOB trap on truncated chunkSize"
      | .error e => if (e.splitOn "chunk OOB").length <= 1 then throw s!"B3c ({qFmt.name}): unexpected error: {e}"

    -- B4a: Tampered neMatmul chunkOffset[1] (non-canonical offset) traps cleanly
    let aVals := C4Tests.mkNonUniformF32 (2 * 4 * 8) 0.1 193
    let bVals := C4Tests.mkNonUniformF32 (2 * 8 * 8) 0.1 197
    let gMm := pbGraph "c5c_b4_mm"
      #[pbVI "a" #[1, 2, 4, 8], pbVI "b" #[1, 2, 8, 8]] #[pbVI "y" #[1, 2, 4, 8]] #[]
      #[pbNode "MatMul" "mm" #["a", "b"] #["y"]]
    let coMm ← compileOnnx (← parseOnnx (pbWrapModel 17 gMm)) { target := .h17 }
    let inSurfsMm := coMm.compiled.info.surfaces.filter (·.direction == .input)
    let inBytesMm ← do
      let s0 := inSurfsMm[0]!; let s1 := inSurfsMm[1]!
      let b0 ← packFp16Surface4D s0.n.toNat s0.channels.toNat s0.height.toNat s0.width.toNat (roundArrF16 aVals)
      let b1 ← packFp16Surface4D s1.n.toNat s1.channels.toNat s1.height.toNat s1.width.toNat (roundArrF16 bVals)
      pure #[b0, b1]
    -- Find the neMatmul task index
    let textBytesMm ← readSlice coMm.compiled.hwx coMm.compiled.info.textSection.offset.toNat coMm.compiled.info.textSection.size.toNat
    let tasksMm ← decodeTaskStream coMm.compiled.info.target textBytesMm
    let mmTaskIdx := (tasksMm.findIdx? (fun t => classifyTask t == .neMatmul)).getD 0
    let offChunk1 ← findM5aTaskRegOffset coMm.compiled.hwx coMm.compiled.info mmTaskIdx (regChunkOffset 1)
    let badMmOff ← putU32LE coMm.compiled.hwx offChunk1 0 -- illegal duplicate offset 0 != 1*chunkSize
    match execHwxBytes badMmOff inBytesMm with
    | .ok _ => throw "B4a: expected matmul chunkOffset trap, but execution succeeded"
    | .error e => if (e.splitOn "chunk offset").length <= 1 then throw s!"B4a: unexpected error: {e}"

    -- B4b: Tampered neMatmul resDmaPlaneStride > rowBN (makes resDmaNStride < M*pSt / OOB) traps cleanly
    let offResPSt ← findM5aTaskRegOffset coMm.compiled.hwx coMm.compiled.info mmTaskIdx regResDmaPlaneStride
    let origPSt ← readU32LE coMm.compiled.hwx offResPSt
    let badMmPSt ← putU32LE coMm.compiled.hwx offResPSt (origPSt + 64)
    match execHwxBytes badMmPSt inBytesMm with
    | .ok _ => throw "B4b: expected matmul resDmaPlaneStride trap, but execution succeeded"
    | .error _ => pure ()
  ))

  -- 11. Broadened engine & format coverage: uint8/uint4 with zero-points, pal2/pal8, fused conv+LUT,
  --     nePool (7x7 max/avg), neChannelReduce (max/min/sum/mean over C), and 3-stage PE chain!
  results := results.push (checkOk "c5c sim broadened: uint8/uint4+zp, pal2/pal8, conv+LUT, nePool, neChannelReduce, 3-stage PE chain (H16 & H17)" (do
    let cin := 8; let cout := 8; let h := 4; let w := 8
    let xVals := roundArrF16 (C4Tests.mkNonUniformF32 (cin * h * w) 0.125 211)
    let inBytes ← packFp16Surface4D 1 cin h w xVals
    let biasVals := roundArrF16 (C4Tests.mkNonUniformF32 cout 0.1 223)
    let biasBytes := mkF16Bytes biasVals
    let convSh : ConvSpec := { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same }

    -- Reference helper for 1x1 conv with explicit dequantized weights & bias
    let refConv1x1 (wF64 : Array Float) (bF64 : Array Float) (actFn : Float → Float := id) : Array Float := Id.run do
      let mut out := Array.replicate (cout * h * w) 0.0
      for oc in [:cout] do
        for oy in [:h] do
          for ox in [:w] do
            let mut acc := bF64[oc]!
            for ci in [:cin] do
              acc := acc + xVals[(ci * h + oy) * w + ox]! * wF64[oc * cin + ci]!
            out := out.set! ((oc * h + oy) * w + ox) (actFn acc)
      return out

    -- 11a. uint8 & uint4 with non-zero zero-points
    let u8Codes := ByteArray.mk (Array.ofFn (n := cout * cin) fun i => ((i.val * 7 + 3) % 15 + 1).toUInt8)
    let u8Zps := Array.ofFn (n := cout) fun i => ((i.val % 5) + 2).toUInt8
    let u8Scales := Array.ofFn (n := cout) fun i => 0.05 + Float.ofNat (i.val % 4) * 0.02
    let u8Spec : QuantWeightSpec := { format := .uint8, codes := u8Codes, scales := u8Scales, zeroPoints := some u8Zps }
    let u4Spec : QuantWeightSpec := { format := .uint4, codes := u8Codes, scales := u8Scales, zeroPoints := some u8Zps }
    let uRefW := (dequantSpecToF64 u8Spec [cout, cin, 1, 1]).getD #[]
    let uRefOut := refConv1x1 uRefW biasVals

    -- 11b. pal2 & pal8
    let pal2Tbl : Array UInt16 := #[-0.3, -0.1, 0.1, 0.3].map floatToF16CanonicalZero
    let pal2Codes := ByteArray.mk (Array.ofFn (n := cout * cin) fun i => ((i.val * 3 + 1) % 4).toUInt8)
    let pal2Spec : QuantWeightSpec := { format := .pal 2, codes := pal2Codes, palette := pal2Tbl }
    let pal2RefOut := refConv1x1 ((dequantSpecToF64 pal2Spec [cout, cin, 1, 1]).getD #[]) biasVals

    let pal8Tbl : Array UInt16 := Array.ofFn (n := 256) fun i => floatToF16CanonicalZero ((Float.ofNat i.val - 128.0) * 0.004)
    let pal8Codes := ByteArray.mk (Array.ofFn (n := cout * cin) fun i => ((i.val * 19 + 5) % 256).toUInt8)
    let pal8Spec : QuantWeightSpec := { format := .pal 8, codes := pal8Codes, palette := pal8Tbl }
    let pal8RefOut := refConv1x1 ((dequantSpecToF64 pal8Spec [cout, cin, 1, 1]).getD #[]) biasVals

    -- 11c. Fused conv1x1 + LUT (gelu)
    let wF16Vals := roundArrF16 (C4Tests.mkNonUniformF32 (cout * cin) 0.1 227)
    let wF16Bytes := mkF16Bytes wF16Vals
    let geluRefOut := refConv1x1 wF16Vals biasVals (evalLutMathF64 .gelu)

    -- 11d. nePool (7x7 valid max & avg)
    let pC := 4; let pH := 10; let pW := 12
    let pX := roundArrF16 (C4Tests.mkNonUniformF32 (pC * pH * pW) 0.125 229)
    let pInBytes ← packFp16Surface4D 1 pC pH pW pX
    let pMaxRef : Array Float := Id.run do
      let mut out := Array.replicate (pC * 4 * 6) 0.0
      for ch in [:pC] do
        for oy in [:4] do
          for ox in [:6] do
            let mut best := -1e30
            for ky in [:7] do
              for kx in [:7] do
                let v := pX[(ch * pH + oy + ky) * pW + ox + kx]!
                if v > best then best := v
            out := out.set! ((ch * 4 + oy) * 6 + ox) best
      return out
    let pAvgRef : Array Float := Id.run do
      let mut out := Array.replicate (pC * 4 * 6) 0.0
      for ch in [:pC] do
        for oy in [:4] do
          for ox in [:6] do
            let mut s := 0.0
            for ky in [:7] do
              for kx in [:7] do
                s := s + pX[(ch * pH + oy + ky) * pW + ox + kx]!
            out := out.set! ((ch * 4 + oy) * 6 + ox) (s / 49.0)
      return out

    -- 11e. neChannelReduce (max, min, sum, mean over C)
    let crRef (op : ReduceOp) : Array Float := Id.run do
      let mut out := Array.replicate (h * w) 0.0
      for oy in [:h] do
        for ox in [:w] do
          let v0 := xVals[(0 * h + oy) * w + ox]!
          let mut acc := v0
          for ci in [1 : cin] do
            let v := xVals[(ci * h + oy) * w + ox]!
            acc := match op with
              | .max => if v > acc then v else acc
              | .min => if v < acc then v else acc
              | _ => acc + v
          let res := if op == .mean then acc / Float.ofNat cin else acc
          out := out.set! (oy * w + ox) res
      return out

    -- 11f. 3-stage PE chain (inScale -> bias -> scale with RNA16Step intermediate rounding!)
    let inScH := floatToF16CanonicalZero 1.5
    let biasH := floatToF16CanonicalZero (-0.25)
    let scH := floatToF16CanonicalZero 0.75
    let chainRef : Array Float := xVals.map fun v =>
      let t1 := f16ToFloat (rna16 (v * f16ToFloat inScH))
      let t2 := f16ToFloat (rna16 (t1 + f16ToFloat biasH))
      f16ToFloat (rna16 (t2 * f16ToFloat scH))

    for tgt in #[Target.h16, Target.h17] do
      let cU8 ← compileConvQuant tgt convSh u8Spec (some biasBytes)
      let sU8 ← execHwxBytesWithStats cU8.hwx #[inBytes]
      assertCloseArr (← unpackFp16Surface4D 1 cout h w sU8.outputs[0]!) uRefOut 1e-2 1e-2 s!"uint8+zp {tgt.name}"

      let cU4 ← compileConvQuant tgt convSh u4Spec (some biasBytes)
      let sU4 ← execHwxBytesWithStats cU4.hwx #[inBytes]
      assertCloseArr (← unpackFp16Surface4D 1 cout h w sU4.outputs[0]!) uRefOut 1e-2 1e-2 s!"uint4+zp {tgt.name}"

      let cP2 ← compileConvQuant tgt convSh pal2Spec (some biasBytes)
      let sP2 ← execHwxBytesWithStats cP2.hwx #[inBytes]
      assertCloseArr (← unpackFp16Surface4D 1 cout h w sP2.outputs[0]!) pal2RefOut 1e-2 1e-2 s!"pal2 {tgt.name}"

      let cP8 ← compileConvQuant tgt convSh pal8Spec (some biasBytes)
      let sP8 ← execHwxBytesWithStats cP8.hwx #[inBytes]
      assertCloseArr (← unpackFp16Surface4D 1 cout h w sP8.outputs[0]!) pal8RefOut 1e-2 1e-2 s!"pal8 {tgt.name}"

      let cLut ← compileConv1x1 tgt { h := h, w := w, cin := cin, cout := cout } wF16Bytes (some biasBytes) (act := .lut .gelu)
      let sLut ← execHwxBytesWithStats cLut.hwx #[inBytes]
      assertCloseArr (← unpackFp16Surface4D 1 cout h w sLut.outputs[0]!) geluRefOut 2e-2 2e-2 s!"conv+LUT gelu {tgt.name}"

      let cNpMax ← compilePool { target := tgt, op := .max, dims := { c := pC, h := pH, w := pW }, kh := 7, kw := 7 }
      let sNpMax ← execHwxBytesWithStats cNpMax.hwx #[pInBytes]
      if sNpMax.stats.nePoolTasks != 1 then throw s!"{tgt.name} nePool max: expected nePoolTasks=1"
      assertCloseArr (← unpackFp16Surface4D 1 pC 4 6 sNpMax.outputs[0]!) pMaxRef 1e-3 1e-3 s!"nePool max {tgt.name}"

      let cNpAvg ← compilePool { target := tgt, op := .avg, dims := { c := pC, h := pH, w := pW }, kh := 7, kw := 7, excludePad := false }
      let sNpAvg ← execHwxBytesWithStats cNpAvg.hwx #[pInBytes]
      if sNpAvg.stats.nePoolTasks != 1 then throw s!"{tgt.name} nePool avg: expected nePoolTasks=1"
      assertCloseArr (← unpackFp16Surface4D 1 pC 4 6 sNpAvg.outputs[0]!) pAvgRef 1e-2 1e-2 s!"nePool avg {tgt.name}"

      for rop in #[ReduceOp.max, ReduceOp.min, ReduceOp.sum, ReduceOp.mean] do
        let cCr ← compileReduce { target := tgt, op := rop, dims := { c := cin, h := h, w := w }, axes := { reduceC := true } }
        let sCr ← execHwxBytesWithStats cCr.hwx #[inBytes]
        if sCr.stats.neChannelReduceTasks != 1 then
          throw s!"{tgt.name} neChannelReduce {rop.name}: expected neChannelReduceTasks=1"
        assertCloseArr (← unpackFp16Surface4D 1 1 h w sCr.outputs[0]!) (crRef rop) 1e-2 1e-2 s!"neChannelReduce {rop.name} {tgt.name}"

      let cCh ← compilePe tgt (.chain (some inScH) (some biasH) (some scH)) { c := cin, h := h, w := w }
      let sCh ← execHwxBytesWithStats cCh.hwx #[inBytes]
      if sCh.stats.peOpTasks != 1 then throw s!"{tgt.name} pe chain: expected peOpTasks=1"
      assertCloseArr (← unpackFp16Surface4D 1 cin h w sCh.outputs[0]!) chainRef 0.0 0.0 s!"pe 3-stage chain {tgt.name}"
  ))

  -- 12. Polymorphic exact `Rat` execution via `execHwxPoly` (readiness check for Part 2 C5MachineSim.lean)
  results := results.push (checkOk "c5c sim exact Rat: polymorphic execHwxPoly with mkRatAneScalar matches exact rational 1x1 conv" (do
    let cin := 4; let cout := 4; let h := 2; let w := 4
    let xInts : Array Int := Array.ofFn (n := cin * h * w) fun i => ((i.val % 5 : Nat) : Int) - 2
    let wInts : Array Int := Array.ofFn (n := cout * cin) fun i => ((i.val % 3 : Nat) : Int) - 1
    let bInts : Array Int := #[1, -1, 2, 0]
    let gb := pbGraph "c5c_rat_1x1" #[pbVI "x" #[1, cin, h, w]] #[pbVI "y" #[1, cout, h, w]]
      #[pbF32Tensor "w" #[cout, cin, 1, 1] (wInts.map Float.ofInt),
        pbF32Tensor "b" #[cout] (bInts.map Float.ofInt)]
      #[pbNode "Conv" "c" #["x", "w", "b"] #["y"]]
    let m ← parseOnnx (pbWrapModel 17 gb)
    let co ← compileOnnx m { target := .h17 }
    let inBytes ← packFp16Surface4D 1 cin h w (xInts.map Float.ofInt)
    let ratScalar : AneScalar Rat := mkRatAneScalar
    let inSurf := (co.compiled.info.surfaces.filter (·.direction == .input))[0]!
    let inSpan := min inSurf.span.toNat inSurf.sect.size.toNat
    let inRat ← @decodeFp16Buffer Rat ratScalar inBytes inSpan "x_rat"
    let (outRats, info, stats) ← @execHwxPoly Rat ratScalar co.compiled.hwx #[inRat]
    if stats.neConvTasks != 1 || outRats.size != 1 then
      throw s!"unexpected Rat execution stats: {repr stats}"
    let outSurf := (info.surfaces.filter (·.direction == .output))[0]!
    let rowElems := outSurf.rowStride.toNat / 2
    let planeElems := outSurf.planeStride.toNat / 2
    let outArr := outRats[0]!
    for oc in [:cout] do
      for oy in [:h] do
        for ox in [:w] do
          let mut exp : Rat := (bInts[oc]! : Rat)
          for ci in [:cin] do
            exp := exp + (xInts[(ci * h + oy) * w + ox]! : Rat) * (wInts[oc * cin + ci]! : Rat)
          let got := outArr.getD (oc * planeElems + oy * rowElems + ox) 0
          if got != exp then
            throw s!"Rat mismatch at oc={oc} y={oy} x={ox}: got={got} != exp={exp}"
  ))

  pure results

end C5cSimTests
