module

public import Library.Numerics.Fourier.Fft.Permutation
public import Library.Numerics.Fourier.Fft.Scatter
public import LeanExe.ProofKit.F64Bits
public import Library.Numerics.Fourier.Fft.Plan

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Partition

open LeanExe.Dialect

def phases (inv half : Array UInt64) (n : UInt64) :=
  LeanExe.build (n / 2) fun t => twiddleWith inv half n t

structure Cached (p : Array UInt64) (m : ℕ) (tw : Array (Float × Float)) : Prop where
  size : p.size = 2 * 2 ^ m
  rev : ∀ i < 2 ^ m, p[i]! = reverse (UInt64.ofNat m) (UInt64.ofNat i)
  get : ∀ t < 2 ^ m / 2, readPhase p (UInt64.ofNat (2 ^ m)) (UInt64.ofNat t) = tw[t]!

theorem powSize {m : ℕ} (hm : m < 62) :
    let n := UInt64.ofNat (2 ^ m)
    n.toNat = 2 ^ m ∧ (n / 2).toNat = 2 ^ m / 2 ∧ (2 * n).toNat = 2 * 2 ^ m := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  dsimp only
  rw [UInt64.toNat_div, UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat, Nat.mod_eq_of_lt (show 2 * 2 ^ m < 2 ^ 64 by omega),
    and_self]

private theorem addresses {m i : ℕ} (hm : m < 62) (hi : i < 2 ^ m / 2) :
    let n := UInt64.ofNat (2 ^ m)
    let t := UInt64.ofNat i
    (n + 2 * t).toNat = 2 ^ m + 2 * i ∧
      (n + 2 * t + 1).toNat = 2 ^ m + 2 * i + 1 := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  dsimp only
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat,
    toNat_ofNat_lt (k := i) (by omega), (powSize hm).1]
  omega

theorem cache_valid (inv half : Array UInt64) {m : ℕ} (hm : m < 62) :
    let n := UInt64.ofNat (2 ^ m)
    Cached (cache inv half n) m (phases inv half n) := by
  let n := UInt64.ofNat (2 ^ m)
  obtain ⟨hn, hn2, h2n⟩ := powSize hm
  let init := permutation n (LeanExe.build (2 * n) fun _ => 0)
  let step := fun (t : UInt64) (out : Array UInt64) =>
    let w := twiddleWith inv half n t
    (out.set! (n + 2 * t).toNat w.1.toBits).set! (n + 2 * t + 1).toNat w.2.toBits
  let P := fun (r : ℕ) (p : Array UInt64) =>
    p.size = 2 * 2 ^ m ∧ (∀ i < 2 ^ m, p[i]! = reverse (UInt64.ofNat m) (UInt64.ofNat i)) ∧
      ∀ t < r, readPhase p n (UInt64.ofNat t) = (phases inv half n)[t]!
  have h0 : P 0 init := by
    obtain ⟨hs, hr⟩ := permutation_get (LeanExe.build (2 * n) fun _ => 0) hm (by
      rw [build_size, h2n]; omega)
    exact ⟨hs.trans ((build_size _ _).trans h2n), hr, by simp⟩
  have next : ∀ i p, i < (n / 2).toNat → P i p → P (i + 1) (step (UInt64.ofNat i) p) := by
    intro i p hi ih
    have hi' : i < 2 ^ m / 2 := by rwa [← hn2]
    obtain ⟨ha, hb⟩ := addresses hm hi'
    have sa : 2 ^ m + 2 * i < p.size := by rw [ih.1]; omega
    have sb : 2 ^ m + 2 * i + 1 < p.size := by rw [ih.1]; omega
    simp only [step, n, ha, hb]
    refine ⟨by simp [ih.1], ?_, ?_⟩
    · intro j hj
      rw [get_set _ _ _ _ (by simpa using sb), get_set _ _ _ _ sa,
        ite_eq_right (by omega), ite_eq_right (by omega), ih.2.1 j hj]
    · intro t ht
      obtain ⟨ha', hb'⟩ := addresses hm (show t < 2 ^ m / 2 by omega)
      unfold readPhase
      rw [ha', hb', get_set _ _ _ _ (by simpa using sb), get_set _ _ _ _ sa,
        get_set _ _ _ _ (by simpa using sb), get_set _ _ _ _ sa]
      by_cases hit : t = i
      · subst t
        rw [phases, build_get hi]
        simp only [ite_eq_right (show 2 ^ m + 2 * i ≠ 2 ^ m + 2 * i + 1 by omega),
          ↓reduceIte, LeanExe.ProofKit.F64Bits.ofBits_toBits]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        have h := ih.2.2 t (by omega)
        unfold readPhase at h
        rwa [ha', hb'] at h
  obtain ⟨hs, hr, ht⟩ := loop_induction (n := n / 2) (f := step) P h0 next
  rw [hn2] at ht
  exact ⟨hs, hr, ht⟩

#print axioms cache_valid

theorem cachedCopy_eq (xs : Array Float) {p : Array UInt64} {tw : Array (Float × Float)}
    {m : ℕ} (hm : m < 62) (hc : Cached p m tw) :
    cachedCopy p xs (UInt64.ofNat (2 ^ m)) =
      LeanExe.build (2 * UInt64.ofNat (2 ^ m)) fun i =>
        xs[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]! := by
  apply build_congr
  intro i hi
  rw [(powSize hm).2.2] at hi
  have h : (i / 2).toNat < 2 ^ m := by
    rw [UInt64.toNat_div, show (2 : UInt64).toNat = 2 from rfl]
    omega
  rw [hc.rev _ h, UInt64.ofNat_toNat]

theorem cachedStage_eq (cur dst : Array Float) {p : Array UInt64} {tw : Array (Float × Float)}
    {m s : ℕ} (hm : m < 62) (hc : Cached p m tw) (hs : s < m)
    (hd : dst.size = (2 * UInt64.ofNat (2 ^ m)).toNat) :
    cachedStage p (UInt64.ofNat (2 ^ m)) (UInt64.ofNat s) cur dst =
      LeanExe.build (2 * UInt64.ofNat (2 ^ m))
        (entry tw (UInt64.ofNat (2 ^ m)) (UInt64.ofNat s) cur) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + s + 1 := ⟨m - s - 1, by omega⟩
  obtain ⟨hN, hL⟩ := lengths hm
  unfold cachedStage
  rw [one_shiftLeft _ (by omega)]
  apply complete _ dst _ _ _ hN hL hd
  intro b hb k hk out
  have look : ∀ t : UInt64, t.toNat < 2 ^ (d + s + 1) / 2 →
      readPhase p (UInt64.ofNat (2 ^ (d + s + 1))) t = tw[t.toNat]! := by
    intro t ht
    simpa only [UInt64.ofNat_toNat] using hc.get t.toNat ht
  have lt : k * 2 ^ d < 2 ^ (d + s + 1) / 2 := by
    rw [pow_succ, Nat.mul_div_cancel _ (by decide), pow_add, mul_comm (2 ^ d)]
    exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨_, _, hdiv, ht, _⟩ :=
    entry_indices d s b k 0 hm hk (by decide) (position hb hk (by decide))
  dsimp only
  rw [look _ (by rw [(address hm hb hk).1, hdiv, ht]; exact lt)]
  exact butterfly tw cur out hm hb hk

theorem cachedCore_eq (inv half : Array UInt64) (xs : Array Float)
    {p : Array UInt64} {m : ℕ} (hm : m < 62)
    (hc : Cached p m (phases inv half (UInt64.ofNat (2 ^ m)))) :
    cachedCore p xs (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) =
      Fft.coreWith inv half xs (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) := by
  rw [coreWith_eq inv half xs m hm, cachedCore, cachedCopy_eq _ hm hc]
  exact stages _ _ _ hm (by rw [build_size]) (by rw [build_size]) _
    fun _ hs _ _ hd => cachedStage_eq _ _ hm hc hs (hd.trans (build_size _ _))

#print axioms cachedCore_eq

end Library.Numerics.Fourier.Fft.Partition
