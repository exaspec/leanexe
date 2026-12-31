module

public import Library.Numerics.Fourier.Fft.InverseAxes

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Rectangle

theorem inverse_accepted {xs : Array Float} {m b : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62)
    (ne : ifftBatch (UInt64.ofNat (2 ^ m)) xs ≠ #[]) : accepted xs m b := by
  apply accepted_of_result hm sz hs
  obtain ⟨k, r, e, sz', hr, ok⟩ := ifftBatchWith_nonempty _ _ _ _ hs ne
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  rw [toNat_ofNat_lt (by omega)] at e
  have : m = k := Nat.pow_right_injective le_rfl e
  subst k
  intro reject
  have p := (fftBatch_get xs m r (by omega) sz' hs hr ok).1
  rw [reject, Array.size_empty, sz'] at p
  exact (by positivity : 0 < 2 * 2 ^ m * r).ne p

theorem column_safe {a b : ℕ} {M E : ℝ} (ha : a ≤ 28) (hb : b ≤ 28)
    (p : 0 ≤ M + E) (small : M + E ≤ 2 ^ 996) :
    M / 2 ^ b + columnError a b M E ≤ 2 ^ 998 := by
  have p1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have p2 : (2 : ℝ) ^ a ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) ha
  have h : (b : ℝ) ≤ 28 := by exact_mod_cast hb
  have w := mul_le_mul_of_nonneg_right (by linarith : (36 * (b : ℝ) + 3) / 2 ^ 53 ≤ 1) p
  have first := div_le_self p p1
  have second := div_le_div_of_nonneg_right w (by positivity : 0 ≤ (2 : ℝ) ^ b)
  unfold columnError
  rw [add_div] at first
  rw [one_mul, add_div M E] at second
  linarith

theorem inverse_pass {xs : Array Float} {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a)
    {x : ℕ → ℕ → ℂ} {u v : ℕ → ℝ} {M E : ℝ}
    (data : ∀ i < 2 ^ a, Total (blockOf xs (2 ^ b) i) (2 ^ b) (x i) (u i) (v i))
    (m : ∑ i ∈ range (2 ^ a), u i ≤ M) (e : ∑ i ∈ range (2 ^ a), v i ≤ E)
    (pass : M + E ≤ 2 ^ 996 ∨ backward (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs ≠ #[]) :
    let out := backward (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs
    out.size = xs.size ∧ ∀ p < 2 ^ a, ∀ q < 2 ^ b,
      ApproxAt (blockOf out (2 ^ b) p) q (Exact.ifft2 a b x p q) (backwardBound a b M E) := by
  let h := UInt64.ofNat (2 ^ a)
  let w := UInt64.ofNat (2 ^ b)
  let y := inverseColumns h w xs
  let z := ifftBatch h y
  have hs := fits ha hb sz
  have pos (i : ℕ) (hi : i ∈ range (2 ^ a)) : 0 ≤ u i + v i :=
    (sum_nonneg fun _ _ => norm_nonneg _).trans (data i (mem_range.mp hi)).computed
  have bound : ∑ i ∈ range (2 ^ a), (u i + v i) ≤ M + E := by
    rw [sum_add_distrib]
    exact add_le_add m e
  have row : accepted xs b (2 ^ a) := by
    rcases pass with small | ne
    · exact (accepted_iff sz hs).mpr fun i hi => (data i hi).accept hb
        ((single_le_sum pos (mem_range.mpr hi)).trans (bound.trans (small.trans (by norm_num))))
    · have nz : z ≠ #[] := transpose_nonempty ne
      have ny : y ≠ #[] := by
        intro bad
        obtain ⟨k, r, _, s, hr, _⟩ := ifftBatchWith_nonempty _ _ h y (by rw [bad]; decide) nz
        rw [bad, Array.size_empty] at s
        exact (by positivity : 0 < 2 * 2 ^ k * r).ne s
      exact inverse_accepted hb sz hs (transpose_nonempty ny)
  have sy : y.size = xs.size := by
    have s := (ifftBatch_get xs b _ (by omega) sz hs (by positivity) row).1
    exact (size (s.trans_lt (by omega)) h w).trans s
  have sy' : y.size = 2 * 2 ^ a * 2 ^ b := by rw [sy, sz, mul_right_comm]
  have col : accepted y a (2 ^ b) := by
    rcases pass with small | ne
    · exact (accepted_iff sy' (by omega)).mpr fun q hq =>
        (inverse_input hb sz hs row data m e hq).accept ha
          (column_safe ha hb ((sum_nonneg pos).trans bound) small)
    · exact inverse_accepted ha sy' (by omega) (transpose_nonempty ne)
  have s : z.size = y.size := (ifftBatch_get y a _ (by omega) sy' (by omega) (by positivity) col).1
  refine ⟨(size (xs := z) (by omega) w h).trans (s.trans sy), ?_⟩
  intro p hp q hq
  have res := (inverse_input hb sz hs row data m e hq).backward ha
    (single_ok sy' (by omega) col hq)
  rw [← Exact.inverse_axes a b x hp hq]
  exact move (inverse_column ha sy' (sy.trans_lt hs) col hq hp) (res.approx p hp)

noncomputable def volume (a b : ℕ) (xs : Array Float) : ℝ :=
  ∑ i ∈ range (2 ^ a), ∑ j ∈ range (2 ^ b), ‖sig (blockOf xs (2 ^ b) i) j‖

theorem inverse_complete {xs : Array Float} {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a)
    (fin : ∀ y ∈ xs, Finite y.toBits)
    (h : volume a b xs ≤ 2 ^ 996 ∨ backward (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs ≠ #[]) :
    let out := backward (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs
    out.size = xs.size ∧ ∀ p < 2 ^ a, ∀ q < 2 ^ b,
      ApproxAt (blockOf out (2 ^ b) p) q
        (Exact.ifft2 a b (fun i => sig (blockOf xs (2 ^ b) i)) p q)
        (backwardBound a b (volume a b xs) 0) := by
  apply inverse_pass ha hb sz
    (u := fun i => ∑ j ∈ range (2 ^ b), ‖sig (blockOf xs (2^b) i) j‖)
    (v := fun _ => 0) _ le_rfl (by simp) (by simpa)
  intro i hi
  refine ⟨blockOf_size _ _ _, ?_, le_rfl, ?_⟩
  · intro j hj
    rw [blockOf_get _ _ _ _ (by omega), blockOf_get _ _ _ _ (by omega)]
    exact ⟨Reductions.Binary64.finite_get _ fin _, Reductions.Binary64.finite_get _ fin _⟩
  · simp

#print axioms inverse_pass
#print axioms inverse_complete

end Rectangle

end Library.Numerics.Fourier.Fft
