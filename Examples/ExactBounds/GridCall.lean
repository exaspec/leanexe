module

public import Examples.ExactBounds.Grid
public import Examples.ExactBounds.Compiled

@[expose] public section

/-!
Calls of the export `lipschitzRange`, function 3 of `compiled.module`, on the words of the adjusted
pairs of a grid cell.  The generated `compiled.lipschitzRange.pure` and `lipschitzRange_eq` give
the results of `rangeResult` from any store, without a trap (`range_call`).  With `lower_status`
and `upper_status`, which hold for any data, the call on an adjusted pair returns status 0 whether
or not any function meets the measurements, and with `lower_result` and `upper_result` the ends
that `lower_call` and `upper_call` state are the cell's extremes under the pair criterion.  The
argument list is the reverse of the order in the function's WebAssembly type, as in
`lipschitzRange_correct`, and so is the result list `status, lo, hi`.
-/

namespace Examples.ExactBounds.Grid

open Wasm LeanExe.Pipeline

variable {n : ℕ} {h M : ℝ} {a b : ℕ → ℝ}

/-- A call of `lipschitzRange` from any store returns without a trap the words of `rangeResult`
and leaves the store unchanged. -/
theorem range_call (env : HostEnv Unit) (store : Store Unit) (w0 w1 hw mw : UInt64) :
    Runs false env compiled.module 3 store [.i64 w0, .i64 w1, .i64 hw, .i64 mw].reverse
      (fun final values => final = store ∧
        values = [.i64 (rangeResult w0 w1 hw mw).1, .i64 (rangeResult w0 w1 hw mw).2.1,
          .i64 (rangeResult w0 w1 hw mw).2.2].reverse) :=
  (compiled.lipschitzRange.pure env store (w0, w1, hw, mw)).mono fun _ values ⟨hs, hv⟩ => by
    refine ⟨hs, ?_⟩
    rw [← List.reverse_reverse values, hv]
    simp [Scalar.values, lipschitzRange_eq]

/-- Under the pair criterion, function 3, `lipschitzRange`, called from any store on the words of
the adjusted lower pair of cell `i`, returns without a trap status 0 and the words of
`rangeResult`, whose `lo` over `2^33` is the least value on the cell, and leaves the store
unchanged. -/
theorem lower_call (env : HostEnv Unit) (store : Store Unit) (hnh : (n : ℝ) * h = 1)
    (hM : 0 ≤ M) (hc : PairCompatible n h M a b) {i : ℕ} (hi : i < n) {l0 l1 hw mw : UInt64}
    (hf : Fits l0 ∧ Fits l1 ∧ Fits hw ∧ Fits mw)
    (e0 : val l0 = lowerEnv n h M a (i * h)) (e1 : val l1 = lowerEnv n h M a ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    Runs false env compiled.module 3 store [.i64 l0, .i64 l1, .i64 hw, .i64 mw].reverse
      (fun final values => final = store ∧
        values = [.i64 0, .i64 (rangeResult l0 l1 hw mw).2.1,
          .i64 (rangeResult l0 l1 hw mw).2.2].reverse ∧
        IsLeast (CellValues n h M a b i)
          (((rangeResult l0 l1 hw mw).2.1.toInt64.toInt : ℝ) / 2 ^ 33)) :=
  (range_call env store l0 l1 hw mw).mono fun _ _ ⟨hs, hv⟩ =>
    ⟨hs, (lower_status (grid_pos hnh).2.le hM hf e0 e1 eh em).2 ▸ hv,
      lower_result hnh hM hc hi hf e0 e1 eh em⟩

/-- Under the pair criterion, function 3, `lipschitzRange`, called from any store on the words of
the adjusted upper pair of cell `i`, returns without a trap status 0 and the words of
`rangeResult`, whose `hi` over `2^33` is the greatest value on the cell, and leaves the store
unchanged. -/
theorem upper_call (env : HostEnv Unit) (store : Store Unit) (hnh : (n : ℝ) * h = 1)
    (hM : 0 ≤ M) (hc : PairCompatible n h M a b) {i : ℕ} (hi : i < n) {u0 u1 hw mw : UInt64}
    (hf : Fits u0 ∧ Fits u1 ∧ Fits hw ∧ Fits mw)
    (e0 : val u0 = upperEnv n h M b (i * h)) (e1 : val u1 = upperEnv n h M b ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    Runs false env compiled.module 3 store [.i64 u0, .i64 u1, .i64 hw, .i64 mw].reverse
      (fun final values => final = store ∧
        values = [.i64 0, .i64 (rangeResult u0 u1 hw mw).2.1,
          .i64 (rangeResult u0 u1 hw mw).2.2].reverse ∧
        IsGreatest (CellValues n h M a b i)
          (((rangeResult u0 u1 hw mw).2.2.toInt64.toInt : ℝ) / 2 ^ 33)) :=
  (range_call env store u0 u1 hw mw).mono fun _ _ ⟨hs, hv⟩ =>
    ⟨hs, (upper_status (grid_pos hnh).2.le hM hf e0 e1 eh em).2 ▸ hv,
      upper_result hnh hM hc hi hf e0 e1 eh em⟩

#print axioms range_call
#print axioms lower_call
#print axioms upper_call

end Examples.ExactBounds.Grid
