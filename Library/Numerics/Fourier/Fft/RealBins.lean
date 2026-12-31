module

public import Library.Numerics.Fourier.Fft.RealError

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

@[inline] def frequency (inv half : Array UInt64) (z : Array Float) (n j : UInt64) : Float × Float :=
  let last := j == n
  let k := if last then 0 else j
  let l := if k == 0 then 0 else n - k
  let ar := z[(2 * k).toNat]!
  let ai := z[(2 * k + 1).toNat]!
  let br := z[(2 * l).toNat]!
  let bi := z[(2 * l + 1).toNat]!
  let u := even ar ai br bi
  let v := odd ar ai br bi
  let t := twiddleWith inv half (2 * n) k
  rotateAdd u v t last

/-- The bins from DC through Nyquist, in order. -/
def recover (inv half : Array UInt64) (z : Array Float) : Array Float :=
  let n := z.size.toUInt64 / 2
  if n == 0 then #[]
  else buildPairs (n + 1) (fun j => frequency inv half z n j)

theorem index (w : UInt64) (hw : w.toNat < 2 ^ 62) :
    (2 * w).toNat = 2 * w.toNat ∧ (2 * w + 1).toNat = 2 * w.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

theorem twiddle_get {m k : ℕ} {n u : UInt64} (hm : m < 28)
    (hn : n.toNat = 2 ^ m) (hu : u.toNat = k) (hk : k < 2^m) :
    (table (m+1))[k]! = twiddleWith invPi halfPi (2*n) u := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have un : u = UInt64.ofNat k := UInt64.toNat_inj.mp (by rw [hu, toNat_ofNat_lt (by omega)])
  have tn : 2 * n = UInt64.ofNat (2 ^ (m + 1)) := by
    apply UInt64.toNat_inj.mp
    rw [(index n (by omega)).1, hn, pow_succ', toNat_ofNat_lt (by omega)]
  rw [un, tn]
  apply build_get
  rw [UInt64.toNat_div, pow_succ', toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat]
  omega

theorem frequency_eq (z : Array Float) {n j : UInt64} {m k e : ℕ} (hm : m < 28)
    (hn : n.toNat = 2 ^ m) (hj : j.toNat = k + e * 2 ^ m) (hk : k < 2 ^ m)
    (h : j.toNat ≤ 2 ^ m) :
    frequency invPi halfPi z n j = bin m z k e := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have he : e = 0 ∨ e = 1 := by
    by_contra! h'
    have : 2 * 2 ^ m ≤ e * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  have last : (j == n) = (e != 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, ← UInt64.toNat_inj]
    rcases he with rfl | rfl <;> simp at hj ⊢ <;> omega
  let u := if e != 0 then (0 : UInt64) else j
  have hu : u.toNat = k := by
    rcases he with rfl | rfl <;> simp [u] <;> simp at hj <;> omega
  let v := if u == 0 then (0 : UInt64) else n - u
  have hv : v.toNat = Exact.lag (2 ^ m) 0 k := by
    have hz : u = 0 ↔ k = 0 := by rw [← UInt64.toNat_inj, hu]; rfl
    simp only [v, beq_iff_eq, hz, Exact.lag, Nat.le_zero, add_zero]
    split
    · simp
    · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), hn, hu]
  have hl := Exact.lag_lt (by positivity : 0 < 2 ^ m) hk
  have ai := index u (by omega)
  have bi := index v (by omega)
  have ht := twiddle_get hm hn hu hk
  simp only [frequency, last]
  change rotateAdd
    (even z[(2*u).toNat]! z[(2*u+1).toNat]! z[(2*v).toNat]! z[(2*v+1).toNat]!)
    (odd z[(2*u).toNat]! z[(2*u+1).toNat]! z[(2*v).toNat]! z[(2*v+1).toNat]!)
    (twiddleWith invPi halfPi (2*n) u) (e != 0) = _
  rw [ai.1, ai.2, bi.1, bi.2, hu, hv, ← ht]
  rfl

theorem recover_approx {xs : Array Float} {m : ℕ} (hm : m < 28)
    (sz : xs.size = 2 * 2 ^ m) (ok : massOk xs 0 xs.size.toUInt64 = true) :
    let out := recover invPi halfPi (fft xs)
    out.size = 2 * (2 ^ m + 1) ∧ ∀ j ≤ 2 ^ m,
      ApproxAt out j (Exact.dft (m+1) (fun i => samples xs i) j) (bound xs m) := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have hp0 : 0 < 2 ^ m := by positivity
  have len : (fft xs).size = 2 * 2 ^ m := fftWith_size _ _ _ _ sz (by omega) ok
  let n := (fft xs).size.toUInt64 / 2
  have hn : n.toNat = 2 ^ m := by
    unfold n
    rw [UInt64.toNat_div, size_toUInt64 _ (by omega), len]
    simp only [UInt64.reduceToNat]
    omega
  have hnz : (n == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, hn, UInt64.reduceToNat]
    exact hp0.ne'
  have hn' : (n + 1).toNat = 2 ^ m + 1 := by
    rw [UInt64.toNat_add, hn]
    simp only [UInt64.reduceToNat]
    omega
  have small : (n + 1).toNat < 2 ^ 63 := by omega
  unfold n at hnz
  simp only [recover, hnz, Bool.false_eq_true, ↓reduceIte]
  refine ⟨(pairs small _).1.trans (by rw [hn']), ?_⟩
  intro j hj
  have hw : (UInt64.ofNat j).toNat = j := toNat_ofNat_lt (by omega)
  apply pairs_approx small _ (by omega)
  obtain ⟨k, e, hk, he, hj'⟩ : ∃ k e : ℕ, k < 2 ^ m ∧ e < 2 ∧ j = k + e * 2 ^ m := by
    rcases lt_or_eq_of_le hj with h | h
    · exact ⟨j, 0, h, by decide, by simp⟩
    · exact ⟨0, 1, hp0, by decide, by simp [h]⟩
  rw [frequency_eq _ hm hn (hw.trans hj') hk (by omega), hj']
  exact bin_approx hm sz ok k hk e he

theorem recover_sound (xs : Array Float) (hs : xs.size < 2 ^ 29)
    (ne : recover invPi halfPi (fft xs) ≠ #[]) :
    ∃ m : ℕ, m < 28 ∧ xs.size = 2 * 2 ^ m ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      (∑ j ∈ range xs.size, |samples xs j|) ≤ 2 ^ 1000 ∧
      (recover invPi halfPi (fft xs)).size = 2 * (2 ^ m + 1) ∧ ∀ j ≤ 2 ^ m,
        ApproxAt (recover invPi halfPi (fft xs)) j
          (Exact.dft (m+1) (fun i => samples xs i) j) (bound xs m) := by
  have nonempty : fft xs ≠ #[] := fun h => ne (by rw [h]; rfl)
  obtain ⟨⟨m, sz⟩, ok⟩ := fftWith_nonempty _ _ _ (by omega) nonempty
  have hm : m < 28 := by
    by_contra! h
    have ht : 2 ^ 28 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
    omega
  have hok : massOk xs (UInt64.ofNat 0) (UInt64.ofNat xs.size) = true := by
    simpa [size_toUInt64 xs (by omega)] using ok
  obtain ⟨fin, mass⟩ := massOk_sound xs 0 xs.size (by omega) (by omega) hok
  exact ⟨m, hm, sz, forall_mem_of_get _ fin, by simpa [samples] using mass,
    recover_approx hm sz ok⟩

theorem recover_complete {xs : Array Float} {m : ℕ} (hm : m < 28)
    (sz : xs.size = 2 * 2 ^ m) (fin : ∀ v ∈ xs, Finite v.toBits)
    (mass : ∑ j ∈ range xs.size, |samples xs j| ≤ 2 ^ 1000 - 2 ^ 981) :
    (recover invPi halfPi (fft xs)).size = 2 * (2 ^ m + 1) := by
  apply (recover_approx hm sz _).1
  apply fft_accepts xs m sz (by omega) fin
  rw [sz, Exact.sum_range_two_mul] at mass
  exact mass

#print axioms recover_sound
#print axioms recover_complete

end Packed

end Library.Numerics.Fourier.Fft
