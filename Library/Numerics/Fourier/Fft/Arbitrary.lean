module

public import Library.Numerics.Fourier.Fft.ChirpProduct

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Bluestein

open Library.Numerics.Float64.Trig (invPi halfPi)

/-- If a mass test rejects, its empty result cannot pass either length test. -/
theorem ok_of_size {xs : Array Float} (hs : xs.size < 2 ^ 64)
    (h : ((fft xs).size.toUInt64 == 0) ≠ true) :
    massOk xs 0 xs.size.toUInt64 = true :=
  (fftWith_nonempty _ _ xs hs (fun e => h (by rw [show fft xs = #[] from e]; rfl))).2

theorem nonempty {m : ℕ} (hm : m ≤ 28) {xs : Array Float} (sz : xs.size = 2 * 2 ^ m) :
    (xs.size.toUInt64 == 0) ≠ true := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  rw [ne_eq, beq_iff_eq, ← UInt64.toNat_inj, size_toUInt64 _ (by omega), sz]
  have : 0 < 2 ^ m := by positivity
  change 2 * 2 ^ m ≠ 0
  omega

theorem run_result (xs : Array Float) {n m : ℕ} (hm : m ≤ 28) (hn : 0 < n)
    (pad : 2*n - 1 ≤ 2 ^ m) (fin : ∀ v ∈ xs, Finite v.toBits)
    (safe : magnitude xs n ≤ 2 ^ 1000)
    (accept : magnitude xs n ≤ 2 ^ 969 ∨
      run invPi halfPi xs (UInt64.ofNat n) (UInt64.ofNat (2 ^ m)) ≠ #[]) :
    Uniform (run invPi halfPi xs (UInt64.ofNat n) (UInt64.ofNat (2 ^ m))) n
      (Exact.transform n (sig xs)) (magnitude xs n) (error m (magnitude xs n)) := by
  have hl : n ≤ 2 ^ m := by omega
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  let N := UInt64.ofNat (2 ^ m)
  let p := phases invPi halfPi (UInt64.ofNat n) N
  let y := premultiply (UInt64.ofNat n) N xs p
  let u := fft y
  let v := ifft p
  let q := multiply N u v
  let w := fft q
  have eq : run invPi halfPi xs (UInt64.ofNat n) N =
      if u.size.toUInt64 == 0 then #[] else if w.size.toUInt64 == 0 then #[]
      else multiply (UInt64.ofNat n) w p := rfl
  have small := sufficient hm (nonnegative xs n)
  have hy := signal hm hn hl fin safe
  have ok : massOk y 0 y.size.toUInt64 = true := by
    rcases accept with s | h
    · exact hy.accept hm (small s).1
    · apply ok_of_size (hy.size.trans_lt (by omega))
      exact fun e => h (eq.trans (ite_eq_left e))
  have hu := hy.forward hm ok
  have ne : (u.size.toUInt64 == 0) ≠ true := nonempty hm hu.size
  rw [ite_eq_right ne] at eq
  have hq := (spectral hm (nonnegative xs n) safe hu (phase_spectrum hm hn hl)).total
  rw [Nat.cast_pow, Nat.cast_ofNat] at hq
  have final : massOk q 0 q.size.toUInt64 = true := by
    rcases accept with s | h
    · exact hq.accept hm (small s).2
    · apply ok_of_size (hq.size.trans_lt (by omega))
      exact fun e => h (eq.trans (ite_eq_left e))
  have hw := hq.forward hm final
  rw [eq, ite_eq_right (nonempty hm (xs := w) hw.size)]
  exact finish hm hn pad le_rfl safe hw.approx

theorem mass_test {xs : Array Float} {n : ℕ} (sz : xs.size = 2*n) (hs : n ≤ 2 ^ 27) :
    ((∀ v ∈ xs, Finite v.toBits) → magnitude xs n ≤ 2 ^ 969 →
      massOk xs 0 xs.size.toUInt64 = true) ∧
    (massOk xs 0 xs.size.toUInt64 = true →
      (∀ v ∈ xs, Finite v.toBits) ∧ magnitude xs n ≤ 2 ^ 1000) := by
  have e : xs.size.toUInt64 = UInt64.ofNat (2*n) := by rw [sz]
  rw [e]
  constructor
  · intro fin mass
    apply massOk_complete xs 0 (2*n) (by omega) (by omega)
    · exact fun j _ => Reductions.Binary64.finite_get _ fin _
    · rw [mass_pairs]
      apply le_trans (b := 2 * magnitude xs n)
      · rw [magnitude, mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [two_mul ‖sig xs j‖, zero_add]
        exact add_le_add (Complex.abs_re_le_norm (sig xs j)) (Complex.abs_im_le_norm (sig xs j))
      · linarith
  · intro ok
    obtain ⟨hf, hg⟩ := massOk_sound xs 0 (2*n) (by omega) (by omega) ok
    rw [mass_pairs] at hg
    refine ⟨forall_mem_of_get _ (by rw [sz]; exact hf), ?_⟩
    unfold magnitude
    apply le_trans _ hg
    exact sum_le_sum fun j _ => by rw [zero_add]; exact Complex.norm_le_abs_re_add_abs_im _

theorem accepted {xs : Array Float} {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 27)
    (sz : xs.size = 2*n) (ok : massOk xs 0 xs.size.toUInt64 = true) :
    transform xs = run invPi halfPi xs (UInt64.ofNat n)
      (UInt64.ofNat (2 ^ Nat.clog 2 (2*n-1))) := by
  have hw : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  have eq : xs.size.toUInt64 / 2 = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    rw [half_size _ (by omega), sz, hw]; omega
  have h0 : 0 < UInt64.ofNat n := by rw [UInt64.lt_iff_toNat_lt, hw]; exact hn
  have bound : UInt64.ofNat n ≤ 134217728 := by rw [UInt64.le_iff_toNat_le, hw]; exact hs
  have hd : xs.size.toUInt64 = 2 * UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    rw [size_toUInt64 _ (by omega), UInt64.toNat_mul, hw, sz]
    simp only [UInt64.reduceToNat]; omega
  unfold transform
  simp only [eq, (pad hn hs).1]
  rw [ite_eq_left (by simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hd, h0⟩, bound⟩, ok⟩)]

theorem complete {xs : Array Float} {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 27)
    (sz : xs.size = 2*n) (fin : ∀ v ∈ xs, Finite v.toBits) (small : magnitude xs n ≤ 2 ^ 969) :
    Uniform (transform xs) n (Exact.transform n (sig xs)) (magnitude xs n)
      (error (Nat.clog 2 (2*n-1)) (magnitude xs n)) := by
  rw [accepted hn hs sz ((mass_test sz hs).1 fin small)]
  exact run_result _ (pad hn hs).2.1 hn (pad hn hs).2.2 fin
    (small.trans (by norm_num)) (.inl small)

theorem sound (xs : Array Float) (hs : xs.size < 2 ^ 64) (h : transform xs ≠ #[]) :
    ∃ n, 0 < n ∧ n ≤ 2 ^ 27 ∧ xs.size = 2*n ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      magnitude xs n ≤ 2 ^ 1000 ∧ Uniform (transform xs) n (Exact.transform n (sig xs))
        (magnitude xs n) (error (Nat.clog 2 (2*n-1)) (magnitude xs n)) := by
  let w := xs.size.toUInt64 / 2
  have test : (xs.size.toUInt64 == 2 * w && 0 < w && w ≤ 134217728 &&
      massOk xs 0 xs.size.toUInt64) = true :=
    of_not_not fun no => h (by unfold transform; exact ite_eq_right no)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at test
  obtain ⟨⟨⟨eq, lo⟩, hi⟩, ok⟩ := test
  have hn : 0 < w.toNat := UInt64.lt_iff_toNat_lt.mp lo
  have cap : w.toNat ≤ 2 ^ 27 := UInt64.le_iff_toNat_le.mp hi
  have sz : xs.size = 2 * w.toNat := by
    have e := congrArg UInt64.toNat eq
    rw [size_toUInt64 xs hs, UInt64.toNat_mul] at e
    simp only [UInt64.reduceToNat] at e
    omega
  obtain ⟨fin, safe⟩ := (mass_test sz cap).2 ok
  refine ⟨w.toNat, hn, cap, sz, fin, safe, ?_⟩
  rw [accepted hn cap sz ok] at h ⊢
  exact run_result _ (pad hn cap).2.1 hn (pad hn cap).2.2 fin safe (.inr h)

#print axioms complete
#print axioms sound

end Bluestein

end Library.Numerics.Fourier.Fft
