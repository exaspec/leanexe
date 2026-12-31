module

public import Library.Numerics.Fourier.Fft.MixedBound

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Mixed

open Library.Numerics.Float64.Trig (invPi halfPi)
open Bluestein (magnitude readPair)

theorem guard (xs : Array Float) (fit : xs.size < 2 ^ 64) (a b : UInt64) :
    (0 < a && a ≤ 134217728 && b ≤ 134217728 && a*b ≤ 134217728 &&
      xs.size.toUInt64 == 2 * (a*b) && massOk xs 0 xs.size.toUInt64) = true ↔
    0 < a.toNat ∧ a.toNat ≤ 2 ^ 27 ∧ b.toNat ≤ 2 ^ 27 ∧ a.toNat * b.toNat ≤ 2 ^ 27 ∧
      xs.size = 2 * (a.toNat * b.toNat) ∧ massOk xs 0 xs.size.toUInt64 = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mul,
    size_toUInt64 xs fit, UInt64.reduceToNat]
  have h : a.toNat ≤ 2 ^ 27 → b.toNat ≤ 2 ^ 27 → a.toNat * b.toNat ≤ 2 ^ 27 * 2 ^ 27 :=
    fun ha hb => Nat.mul_le_mul ha hb
  constructor
  · rintro ⟨⟨⟨⟨⟨p, ha⟩, hb⟩, hn⟩, he⟩, ok⟩
    have := h ha hb
    exact ⟨p, ha, hb, by omega, by omega, ok⟩
  · rintro ⟨p, ha, hb, hn, he, ok⟩
    exact ⟨⟨⟨⟨⟨p, ha⟩, hb⟩, by omega⟩, by omega⟩, ok⟩

theorem passed {xs : Array Float} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a*b ≤ 2 ^ 27) (sz : xs.size = 2 * (a*b)) (ok : massOk xs 0 xs.size.toUInt64 = true) :
    let u := UInt64.ofNat a
    let v := UInt64.ofNat b
    let ys := fftBatch v (Rectangle.transpose v u xs)
    transform xs u v = if ys.size.toUInt64 == 0 then #[]
      else combine u v ys (roots invPi halfPi (u*v)) := by
  have p := (Nat.le_mul_of_pos_right a hb).trans hs
  have q := (Nat.le_mul_of_pos_left b ha).trans hs
  unfold transform mixedWith
  dsimp only
  rw [ite_eq_left ((guard xs (by omega) _ _).mpr (by
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact ⟨ha, p, q, hs, sz, ok⟩))]
  rfl

theorem complete {xs : Array Float} {a m : ℕ} (ha : 0 < a) (hs : a*2^m ≤ 2 ^ 27)
    (sz : xs.size = 2 * (a*2^m)) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : magnitude xs (a*2^m) ≤ 2 ^ 969) :
    Uniform (transform xs (UInt64.ofNat a) (UInt64.ofNat (2^m))) (a*2^m)
      (Exact.transform (a*2^m) (sig xs)) (magnitude xs (a*2^m)) (error a m (magnitude xs (a*2^m))) := by
  have cap : a*2^m ≤ 2 ^ 28 := by omega
  have hm : m ≤ 28 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ ha).trans cap)
  have eq := rows_size sz cap
  have fit : (Rectangle.transpose (UInt64.ofNat (2^m)) (UInt64.ofNat a) xs).size < 2 ^ 62 := by
    rw [Rectangle.size (by omega)]; omega
  have ok := Rectangle.accept_rows hm eq fit (by
    intro r hr i hi
    have h (e : ℕ) (he : e < 2) : Finite (rows xs a (2^m) r)[2*i+e]!.toBits := by
      rw [row_get sz cap hr hi he]
      exact Reductions.Binary64.finite_get _ fin _
    exact ⟨h 0 (by decide), h 1 (by decide)⟩)
    (fun r hr => (single_mass sz cap hr).trans (small.trans (by norm_num)))
  rw [passed ha (by positivity) hs sz ((Bluestein.mass_test sz hs).1 fin small)]
  have size := (fftBatch_get _ _ _ (by omega) eq fit ha ok).1
  have pos : 0 < a * 2 ^ m := by positivity
  rw [ite_eq_right (by
    rw [size, Rectangle.size (by omega), beq_iff_eq, ← UInt64.toNat_inj, size_toUInt64 _ (by omega)]
    change xs.size ≠ 0
    omega)]
  exact combine_result ha hm sz cap (small.trans (by norm_num)) ok

theorem sound {xs : Array Float} {a b : UInt64} (fit : xs.size < 2 ^ 64)
    (h : transform xs a b ≠ #[]) :
    ∃ m, b.toNat = 2 ^ m ∧ 0 < a.toNat ∧ a.toNat * 2^m ≤ 2 ^ 27 ∧
      xs.size = 2 * (a.toNat * 2^m) ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      magnitude xs (a.toNat * 2^m) ≤ 2 ^ 1000 ∧
      Uniform (transform xs a b) (a.toNat * 2^m) (Exact.transform (a.toNat * 2^m) (sig xs))
        (magnitude xs (a.toNat * 2^m)) (error a.toNat m (magnitude xs (a.toNat * 2^m))) := by
  have test := (guard xs fit a b).mp (of_not_not fun no =>
    h (by unfold transform mixedWith; exact ite_eq_right no))
  have ne : fftBatch b (Rectangle.transpose b a xs) ≠ #[] := by
    intro e
    apply h
    unfold transform mixedWith
    dsimp only
    rw [ite_eq_left ((guard xs fit a b).mpr test)]
    exact ite_eq_left (by rw [show fftBatchWith invPi halfPi b (Rectangle.transpose b a xs) = #[] from e]; rfl)
  obtain ⟨ha, _, _, hs, sz, ok⟩ := test
  have hs' : (Rectangle.transpose b a xs).size < 2 ^ 62 := by rw [Rectangle.size fit]; omega
  obtain ⟨m, _, hb, _, _, _⟩ := fftBatchWith_nonempty _ _ _ _ hs' ne
  rw [hb] at sz hs
  obtain ⟨fin, bound⟩ := (Bluestein.mass_test sz hs).2 ok
  refine ⟨m, hb, ha, hs, sz, fin, bound, ?_⟩
  have hm : m ≤ 28 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ ha).trans (hs.trans (by decide)))
  have cap : a.toNat * 2^m ≤ 2 ^ 28 := by omega
  have eb : UInt64.ofNat (2^m) = b := by rw [← hb]; simp
  have p : transform xs (UInt64.ofNat a.toNat) (UInt64.ofNat (2^m)) ≠ #[] := by simpa [eb] using h
  have safe := rows_size sz cap
  have tr := Rectangle.accepted_of_result hm safe (by simpa [eb] using hs') (by simpa [eb] using ne)
  have eq := passed ha (by positivity) hs sz ok
  rw [eq] at p
  have res := eq.trans (ite_eq_right (fun bad => p (ite_eq_left bad)))
  have result := combine_result ha hm sz cap bound tr
  dsimp only at result
  rw [← res] at result
  simpa [eb] using result

#print axioms complete
#print axioms sound

end Mixed

end Library.Numerics.Fourier.Fft
