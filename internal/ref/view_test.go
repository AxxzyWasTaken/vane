package ref

import (
	"math"
	"math/bits"
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func mkSeqTensor(t *testing.T, n, c, h, w int) Tensor {
	t.Helper()
	x, err := NewTensor(n, c, h, w)
	if err != nil {
		t.Fatal(err)
	}
	for i := range x.Data {
		// Distinct deterministic fp16 bit patterns
		x.Data[i] = uint16(0x3800 + (i % 1024))
	}
	return x
}

func TestViewTransposeSliceConcatSplitReshape(t *testing.T) {
	// 1. Transpose W-preserving (C<->H) & T-mode (C<->W) & 4D N>1
	x := mkSeqTensor(t, 2, 4, 3, 6)
	trCH, err := Transpose(x, [4]int{0, 2, 1, 3})
	if err != nil {
		t.Fatalf("Transpose C<->H failed: %v", err)
	}
	if trCH.N != 2 || trCH.C != 3 || trCH.H != 4 || trCH.W != 6 {
		t.Fatalf("unexpected trCH shape: (%d,%d,%d,%d)", trCH.N, trCH.C, trCH.H, trCH.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 4; c++ {
			for h := 0; h < 3; h++ {
				for w := 0; w < 6; w++ {
					got := trCH.Data[trCH.Index(n, h, c, w)]
					want := x.Data[x.Index(n, c, h, w)]
					if got != want {
						t.Fatalf("trCH(%d,%d,%d,%d) = 0x%04x, want 0x%04x", n, h, c, w, got, want)
					}
				}
			}
		}
	}

	trCW, err := Transpose(x, [4]int{0, 3, 2, 1})
	if err != nil {
		t.Fatalf("Transpose C<->W failed: %v", err)
	}
	if trCW.N != 2 || trCW.C != 6 || trCW.H != 3 || trCW.W != 4 {
		t.Fatalf("unexpected trCW shape: (%d,%d,%d,%d)", trCW.N, trCW.C, trCW.H, trCW.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 4; c++ {
			for h := 0; h < 3; h++ {
				for w := 0; w < 6; w++ {
					got := trCW.Data[trCW.Index(n, w, h, c)]
					want := x.Data[x.Index(n, c, h, w)]
					if got != want {
						t.Fatalf("trCW(%d,%d,%d,%d) = 0x%04x, want 0x%04x", n, w, h, c, got, want)
					}
				}
			}
		}
	}

	// 2. Slice with stride along H and offset along N, C, W
	xS := mkSeqTensor(t, 4, 8, 6, 64)
	sl, err := Slice(xS, [4]int{1, 2, 1, 32}, [4]int{3, 6, 6, 64}, [4]int{1, 1, 2, 1})
	if err != nil {
		t.Fatalf("Slice failed: %v", err)
	}
	if sl.N != 2 || sl.C != 4 || sl.H != 3 || sl.W != 32 {
		t.Fatalf("unexpected slice shape: (%d,%d,%d,%d)", sl.N, sl.C, sl.H, sl.W)
	}
	for on := 0; on < sl.N; on++ {
		for oc := 0; oc < sl.C; oc++ {
			for oh := 0; oh < sl.H; oh++ {
				for ow := 0; ow < sl.W; ow++ {
					got := sl.Data[sl.Index(on, oc, oh, ow)]
					want := xS.Data[xS.Index(1+on, 2+oc, 1+oh*2, 32+ow)]
					if got != want {
						t.Fatalf("slice mismatch at (%d,%d,%d,%d)", on, oc, oh, ow)
					}
				}
			}
		}
	}

	// 3. SplitPart + Concat round-trip across C, H, W
	for _, tc := range []struct {
		axis  int
		sizes []int
	}{
		{1, []int{2, 3, 3}},
		{2, []int{2, 4}},
		{3, []int{32, 32}},
	} {
		parts := make([]Tensor, len(tc.sizes))
		for p := range tc.sizes {
			pt, err := SplitPart(xS, tc.axis, tc.sizes, p)
			if err != nil {
				t.Fatalf("SplitPart axis=%d part=%d failed: %v", tc.axis, p, err)
			}
			parts[p] = pt
		}
		cat, err := Concat(parts, tc.axis)
		if err != nil {
			t.Fatalf("Concat axis=%d failed: %v", tc.axis, err)
		}
		if cat.N != xS.N || cat.C != xS.C || cat.H != xS.H || cat.W != xS.W {
			t.Fatalf("Concat axis=%d shape mismatch", tc.axis)
		}
		for i := range xS.Data {
			if cat.Data[i] != xS.Data[i] {
				t.Fatalf("SplitPart+Concat axis=%d round-trip mismatch at %d", tc.axis, i)
			}
		}
	}

	// 4. Reshape
	rs, err := Reshape(xS, [4]int{2, 16, 12, 32})
	if err != nil {
		t.Fatalf("Reshape failed: %v", err)
	}
	if rs.N != 2 || rs.C != 16 || rs.H != 12 || rs.W != 32 {
		t.Fatalf("unexpected reshape shape")
	}
	for i := range xS.Data {
		if rs.Data[i] != xS.Data[i] {
			t.Fatalf("Reshape mismatch at %d", i)
		}
	}

	// 5. Negative error checks
	if _, err := Transpose(x, [4]int{0, 1, 1, 3}); err == nil {
		t.Fatal("expected error for duplicate axis in Transpose")
	}
	if _, err := Slice(x, [4]int{0, 0, 0, 0}, [4]int{2, 4, 3, 6}, [4]int{1, 0, 1, 1}); err == nil {
		t.Fatal("expected error for zero step in Slice")
	}
	if _, err := Concat([]Tensor{x}, 1); err == nil {
		t.Fatal("expected error for single-input Concat")
	}
	if _, err := SplitPart(x, 1, []int{2, 3}, 0); err == nil {
		t.Fatal("expected error for mismatched split sizes sum")
	}
	if _, err := Reshape(x, [4]int{1, 1, 1, 5}); err == nil {
		t.Fatal("expected error for mismatched Reshape element count")
	}
}

func TestEvalGraphM5cUnetAndTransformerFFN(t *testing.T) {
	// 1. U-Net skip-concat graph: conv3x3 -> conv1x1 -> concat(C) -> conv1x1
	axisC := 1
	unetSpec := GraphSpec{
		Target: "h17",
		Inputs: []GraphInputSpec{{Name: "x", C: 4, H: 4, W: 8}},
		Nodes: []GraphNodeSpec{
			{ID: "enc", Op: "conv3x3", Mode: "dense", Cout: 4, Stride: 1, Pad: "same", Relu: true, Inputs: []string{"x"}},
			{ID: "mid", Op: "conv1x1", Cout: 4, Relu: true, Inputs: []string{"enc"}},
			{ID: "cat", Op: "concat", Axis: &axisC, Inputs: []string{"mid", "enc"}},
			{ID: "dec", Op: "conv1x1", Cout: 4, Inputs: []string{"cat"}},
		},
	}
	xU, _ := NewTensor(1, 4, 4, 8)
	for i := range xU.Data {
		xU.Data[i] = fp16.FromFloat64(float64(i%7-3) * 0.25)
	}
	mkW := func(n int) []uint16 {
		w := make([]uint16, n)
		for i := range w {
			w[i] = fp16.FromFloat64(float64(i%5-2) * 0.125)
		}
		return w
	}
	uWeights := map[string]GraphNodeWeights{
		"enc": {Weights: mkW(4 * 4 * 9)},
		"mid": {Weights: mkW(4 * 4)},
		"dec": {Weights: mkW(4 * 8)},
	}
	yUQ, envU, err := EvalGraphQ1516(unetSpec, map[string]Tensor{"x": xU}, uWeights)
	if err != nil {
		t.Fatalf("U-Net EvalGraphQ1516 failed: %v", err)
	}
	yUF, _, err := EvalGraphF64(unetSpec, map[string]Tensor{"x": xU}, uWeights)
	if err != nil {
		t.Fatalf("U-Net EvalGraphF64 failed: %v", err)
	}
	if envU["cat"].C != 8 || yUQ.C != 4 || yUF.C != 4 {
		t.Fatalf("unexpected U-Net shapes: cat.C=%d out.C=%d", envU["cat"].C, yUQ.C)
	}

	// 2. Large-hidden Transformer FFN graph with linear + GELU + RMSNorm + residual
	eps := 0.001
	ffnSpec := GraphSpec{
		Target: "h17",
		Inputs: []GraphInputSpec{{Name: "x", C: 16, H: 1, W: 8}},
		Nodes: []GraphNodeSpec{
			{ID: "sq", Op: "pe", PeOp: "square", Inputs: []string{"x"}},
			{ID: "ms", Op: "reduce", ReduceOp: "mean", Axes: "c", Inputs: []string{"sq"}},
			{ID: "ms_eps", Op: "pe", PeOp: "sadd", Scalar: &eps, Inputs: []string{"ms"}},
			{ID: "inv_rms", Op: "lut", Act: &GraphActSpec{Name: "rsqrt"}, Inputs: []string{"ms_eps"}},
			{ID: "norm", Op: "pe", PeOp: "mul", Inputs: []string{"x", "inv_rms"}},
			{ID: "up", Op: "linear", K: 16, N: 32, Act: &GraphActSpec{Name: "gelu"}, Inputs: []string{"norm"}},
			{ID: "down", Op: "linear", K: 32, N: 16, Inputs: []string{"up"}},
			{ID: "out", Op: "pe", PeOp: "add", Inputs: []string{"down", "x"}},
		},
	}
	xF, _ := NewTensor(1, 16, 1, 8)
	for i := range xF.Data {
		xF.Data[i] = fp16.FromFloat64(float64(i%9-4) * 0.25)
	}
	fWeights := map[string]GraphNodeWeights{
		"up":   {Weights: mkW(32 * 16)},
		"down": {Weights: mkW(16 * 32)},
	}
	yFQ, envF, err := EvalGraphQ1516(ffnSpec, map[string]Tensor{"x": xF}, fWeights)
	if err != nil {
		t.Fatalf("FFN EvalGraphQ1516 failed: %v", err)
	}
	yFF, _, err := EvalGraphF64(ffnSpec, map[string]Tensor{"x": xF}, fWeights)
	if err != nil {
		t.Fatalf("FFN EvalGraphF64 failed: %v", err)
	}
	if envF["up"].C != 32 || yFQ.C != 16 || yFF.C != 16 {
		t.Fatalf("unexpected FFN shapes: up.C=%d out.C=%d", envF["up"].C, yFQ.C)
	}
	cmp, err := CompareFP16(yFQ.Data, yFF.Data, 5e-2, 5e-2, nil)
	if err != nil || !cmp.Passed {
		t.Fatalf("FFN Q15.16 vs F64 compare failed: %+v err=%v", cmp, err)
	}

	// 3. View-chained graph: transpose -> slice -> reshape
	viewSpec := GraphSpec{
		Target: "h17",
		Inputs: []GraphInputSpec{{Name: "x", C: 4, H: 8, W: 32}},
		Nodes: []GraphNodeSpec{
			{ID: "tr", Op: "transpose", Perm: []int{0, 2, 1, 3}, Inputs: []string{"x"}},
			{ID: "sl", Op: "slice", Begin: []int{0, 0, 0, 0}, End: []int{1, 4, 4, 32}, Inputs: []string{"tr"}},
			{ID: "rs", Op: "reshape", OutShape: []int{1, 8, 2, 32}, Inputs: []string{"sl"}},
		},
	}
	xV := mkSeqTensor(t, 1, 4, 8, 32)
	yVQ, _, err := EvalGraphQ1516(viewSpec, map[string]Tensor{"x": xV}, nil)
	if err != nil {
		t.Fatalf("View graph EvalGraphQ1516 failed: %v", err)
	}
	yVF, _, err := EvalGraphF64(viewSpec, map[string]Tensor{"x": xV}, nil)
	if err != nil {
		t.Fatalf("View graph EvalGraphF64 failed: %v", err)
	}
	if yVQ.C != 8 || yVQ.H != 2 || yVQ.W != 32 {
		t.Fatalf("unexpected view graph output shape: (%d,%d,%d,%d)", yVQ.N, yVQ.C, yVQ.H, yVQ.W)
	}
	for i := range yVQ.Data {
		if yVQ.Data[i] != yVF.Data[i] {
			t.Fatalf("view graph exact mismatch at %d", i)
		}
	}
}

func TestDepthToSpaceAndSpaceToDepth(t *testing.T) {
	// 1. DepthToSpace DCR and CRD for blocksize = 1, 2, 3 (including N > 1)
	for _, tc := range []struct {
		n, cOut, h, w, b int
	}{
		{1, 3, 4, 6, 1},
		{2, 3, 4, 5, 2},
		{1, 2, 3, 4, 3},
	} {
		inC := tc.cOut * tc.b * tc.b
		x := mkSeqTensor(t, tc.n, inC, tc.h, tc.w)

		for _, mode := range []string{"", "DCR", "CRD"} {
			got, err := DepthToSpace(x, tc.b, mode)
			if err != nil {
				t.Fatalf("DepthToSpace(b=%d, mode=%q) failed: %v", tc.b, mode, err)
			}
			if got.N != tc.n || got.C != tc.cOut || got.H != tc.h*tc.b || got.W != tc.w*tc.b {
				t.Fatalf("DepthToSpace(b=%d, mode=%q) shape (%d,%d,%d,%d)", tc.b, mode, got.N, got.C, got.H, got.W)
			}
			effMode := mode
			if effMode == "" {
				effMode = "DCR"
			}
			for n := 0; n < tc.n; n++ {
				for c := 0; c < tc.cOut; c++ {
					for oy := 0; oy < tc.h*tc.b; oy++ {
						y, by := oy/tc.b, oy%tc.b
						for ox := 0; ox < tc.w*tc.b; ox++ {
							ix, bx := ox/tc.b, ox%tc.b
							var ic int
							if effMode == "DCR" {
								ic = (by*tc.b+bx)*tc.cOut + c
							} else {
								ic = (c*tc.b+by)*tc.b + bx
							}
							want := x.Data[x.Index(n, ic, y, ix)]
							actual := got.Data[got.Index(n, c, oy, ox)]
							if actual != want {
								t.Fatalf("DepthToSpace(b=%d, %s) at (%d,%d,%d,%d) = 0x%04x, want 0x%04x",
									tc.b, effMode, n, c, oy, ox, actual, want)
							}
						}
					}
				}
			}

			// Exact inverse round-trip: SpaceToDepth(DepthToSpace_DCR(x)) == x
			if effMode == "DCR" {
				rt, err := SpaceToDepth(got, tc.b)
				if err != nil {
					t.Fatalf("SpaceToDepth round-trip (b=%d) failed: %v", tc.b, err)
				}
				if rt.N != x.N || rt.C != x.C || rt.H != x.H || rt.W != x.W {
					t.Fatalf("SpaceToDepth round-trip shape mismatch")
				}
				for i := range x.Data {
					if rt.Data[i] != x.Data[i] {
						t.Fatalf("SpaceToDepth(DepthToSpace_DCR(x)) mismatch at %d (b=%d): got 0x%04x, want 0x%04x",
							i, tc.b, rt.Data[i], x.Data[i])
					}
				}
			}
		}
	}

	// 2. SpaceToDepth forward + inverse DepthToSpace(DCR) round-trip
	for _, tc := range []struct {
		n, c, hOut, wOut, b int
	}{
		{1, 3, 4, 6, 1},
		{2, 3, 5, 4, 2},
		{1, 2, 3, 4, 3},
	} {
		x := mkSeqTensor(t, tc.n, tc.c, tc.hOut*tc.b, tc.wOut*tc.b)
		s2d, err := SpaceToDepth(x, tc.b)
		if err != nil {
			t.Fatalf("SpaceToDepth(b=%d) failed: %v", tc.b, err)
		}
		if s2d.N != tc.n || s2d.C != tc.c*tc.b*tc.b || s2d.H != tc.hOut || s2d.W != tc.wOut {
			t.Fatalf("SpaceToDepth(b=%d) shape (%d,%d,%d,%d)", tc.b, s2d.N, s2d.C, s2d.H, s2d.W)
		}
		for n := 0; n < tc.n; n++ {
			for by := 0; by < tc.b; by++ {
				for bx := 0; bx < tc.b; bx++ {
					for c := 0; c < tc.c; c++ {
						oc := (by*tc.b+bx)*tc.c + c
						for oy := 0; oy < tc.hOut; oy++ {
							for ox := 0; ox < tc.wOut; ox++ {
								got := s2d.Data[s2d.Index(n, oc, oy, ox)]
								want := x.Data[x.Index(n, c, oy*tc.b+by, ox*tc.b+bx)]
								if got != want {
									t.Fatalf("SpaceToDepth(b=%d) mismatch at (%d,%d,%d,%d): got 0x%04x, want 0x%04x",
										tc.b, n, oc, oy, ox, got, want)
								}
							}
						}
					}
				}
			}
		}
		rt, err := DepthToSpace(s2d, tc.b, "DCR")
		if err != nil {
			t.Fatalf("DepthToSpace(DCR) round-trip (b=%d) failed: %v", tc.b, err)
		}
		for i := range x.Data {
			if rt.Data[i] != x.Data[i] {
				t.Fatalf("DepthToSpace_DCR(SpaceToDepth(x)) mismatch at %d (b=%d)", i, tc.b)
			}
		}
	}

	// 3. Negative error checks
	x := mkSeqTensor(t, 1, 12, 6, 8)
	if _, err := DepthToSpace(x, 0, "DCR"); err == nil {
		t.Fatal("expected error for DepthToSpace blocksize=0")
	}
	if _, err := DepthToSpace(x, -2, "DCR"); err == nil {
		t.Fatal("expected error for DepthToSpace negative blocksize")
	}
	if _, err := DepthToSpace(x, 2, "BAD"); err == nil {
		t.Fatal("expected error for DepthToSpace unknown mode")
	}
	if _, err := DepthToSpace(x, 3, "DCR"); err == nil {
		t.Fatal("expected error for DepthToSpace C=12 not divisible by 9")
	}
	if _, err := SpaceToDepth(x, 0); err == nil {
		t.Fatal("expected error for SpaceToDepth blocksize=0")
	}
	if _, err := SpaceToDepth(x, -1); err == nil {
		t.Fatal("expected error for SpaceToDepth negative blocksize")
	}
	if _, err := SpaceToDepth(x, 4); err == nil {
		t.Fatal("expected error for SpaceToDepth H=6 not divisible by 4")
	}
	if _, err := SpaceToDepth(x, 3); err == nil {
		t.Fatal("expected error for SpaceToDepth W=8 not divisible by 3")
	}
}

func TestDepthToSpaceAndSpaceToDepthOverflow(t *testing.T) {
	halfShift := 1 << (bits.UintSize / 2)       // 1 << 32 on 64-bit (square wraps to 0)
	nearHalfShift := 1 << (bits.UintSize/2 - 1) // 1 << 31 on 64-bit (square is 1 << 62)

	x := mkSeqTensor(t, 1, 12, 6, 8)

	// DepthToSpace: overflow-inducing and out-of-range blocksize values must return errors without panicking.
	d2sBlocks := []struct {
		name string
		b    int
	}{
		{"blocksize_gt_sqrt_C", 4},
		{"blocksize_gt_C", x.C + 1},
		{"near_half_word_shift", nearHalfShift},
		{"half_word_shift_zero_square", halfShift},
		{"max_int_one_square", math.MaxInt},
	}
	for _, tc := range d2sBlocks {
		for _, mode := range []string{"DCR", "CRD"} {
			if _, err := DepthToSpace(x, tc.b, mode); err == nil {
				t.Fatalf("DepthToSpace(%s, b=%d, mode=%s): expected error, got nil", tc.name, tc.b, mode)
			}
		}
	}

	// DepthToSpace: output spatial dimension overflow (x.H * blocksize overflows int).
	d2sHugeH := Tensor{N: 1, C: 4, H: 1 << (bits.UintSize - 2), W: 1, Data: nil}
	if _, err := DepthToSpace(d2sHugeH, 2, "DCR"); err == nil {
		t.Fatal("DepthToSpace(huge H): expected overflow error, got nil")
	}
	d2sHugeW := Tensor{N: 1, C: 4, H: 1, W: 1 << (bits.UintSize - 2), Data: nil}
	if _, err := DepthToSpace(d2sHugeW, 2, "CRD"); err == nil {
		t.Fatal("DepthToSpace(huge W): expected overflow error, got nil")
	}

	// SpaceToDepth: overflow-inducing and out-of-range blocksize values on normal tensor.
	s2dBlocks := []struct {
		name string
		b    int
	}{
		{"blocksize_gt_H", x.H + 1},
		{"blocksize_gt_W", x.W + 1},
		{"blocksize_gt_C", x.C + 1},
		{"near_half_word_shift", nearHalfShift},
		{"half_word_shift_zero_square", halfShift},
		{"max_int_one_square", math.MaxInt},
	}
	for _, tc := range s2dBlocks {
		if _, err := SpaceToDepth(x, tc.b); err == nil {
			t.Fatalf("SpaceToDepth(%s, b=%d): expected error, got nil", tc.name, tc.b)
		}
	}

	// SpaceToDepth: crafted tensors where blocksize divides H and W, exercising b*b and C*b^2 overflow checks.
	s2dCrafted := []struct {
		name string
		in   Tensor
		b    int
	}{
		{
			name: "b2_wraps_to_zero",
			in:   Tensor{N: 1, C: 1, H: halfShift, W: halfShift, Data: nil},
			b:    halfShift,
		},
		{
			name: "b2_wraps_to_one",
			in:   Tensor{N: 1, C: 1, H: math.MaxInt, W: math.MaxInt, Data: []uint16{0}},
			b:    math.MaxInt,
		},
		{
			name: "outC_overflows_int",
			in:   Tensor{N: 1, C: 4, H: nearHalfShift, W: nearHalfShift, Data: nil},
			b:    nearHalfShift,
		},
	}
	for _, tc := range s2dCrafted {
		if _, err := SpaceToDepth(tc.in, tc.b); err == nil {
			t.Fatalf("SpaceToDepth(%s, b=%d): expected overflow error, got nil", tc.name, tc.b)
		}
	}

	// Reshape: outShape product wrapping to len(x.Data) must return an error.
	one := mkSeqTensor(t, 1, 1, 1, 1)
	if _, err := Reshape(one, [4]int{1, 1, math.MaxInt, math.MaxInt}); err == nil {
		t.Fatal("Reshape(overflowing outShape): expected error, got nil")
	}
}
