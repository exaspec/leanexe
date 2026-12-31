module

public import Library.Numerics.Fourier.Fft.Unpack

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open LeanExe.Dialect

/-- Evaluate each complex output once and store the two coordinates consecutively. -/
@[inline] def buildPairs (n : UInt64) (f : UInt64 → Float × Float) : Array Float :=
  LeanExe.loop n (LeanExe.build (2 * n) fun _ => 0.0) fun i out =>
    let p := f i
    let out := out.set! (2 * i).toNat p.1
    out.set! (2 * i + 1).toNat p.2

theorem pairs {n : UInt64} (hn : n.toNat < 2 ^ 63) (f : UInt64 → Float × Float) :
    (buildPairs n f).size = 2 * n.toNat ∧ ∀ k < n.toNat,
      ((buildPairs n f)[2 * k]!, (buildPairs n f)[2 * k + 1]!) = f (UInt64.ofNat k) := by
  let P := fun (i : ℕ) (out : Array Float) => out.size = 2 * n.toNat ∧
    ∀ k < i, (out[2 * k]!, out[2 * k + 1]!) = f (UInt64.ofNat k)
  unfold buildPairs
  apply loop_induction P
  · refine ⟨?_, by simp⟩
    rw [build_size, UInt64.toNat_mul]
    change 2 * n.toNat % 2 ^ 64 = _
    omega
  · intro i out hi h
    have ui : (UInt64.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
    have u : (2 * UInt64.ofNat i).toNat = 2 * i := by
      rw [UInt64.toNat_mul, ui]
      exact Nat.mod_eq_of_lt (by change 2 * i < 2 ^ 64; omega)
    have v : (2 * UInt64.ofNat i + 1).toNat = 2 * i + 1 := by
      rw [UInt64.toNat_add, u]
      exact Nat.mod_eq_of_lt (by change 2 * i + 1 < 2 ^ 64; omega)
    simp only [u, v, P]
    refine ⟨by simp [h.1], ?_⟩
    intro k hk
    have lt : 2 * i + 1 < out.size := by rw [h.1]; omega
    have h1 : 2 * i < out.size := by omega
    rw [get_set _ _ _ _ (by simpa using lt), get_set _ _ _ _ h1,
      get_set _ _ _ _ (by simpa using lt), get_set _ _ _ _ h1]
    by_cases e : k = i
    · subst k
      simp
    · simpa only [ite_eq_right (show 2*k ≠ 2*i+1 by omega), ite_eq_right (show 2*k ≠ 2*i by omega),
        ite_eq_right (show 2*k+1 ≠ 2*i+1 by omega), ite_eq_right (show 2*k+1 ≠ 2*i by omega)] using
        h.2 k (by omega)

theorem pairs_approx {n : UInt64} (hn : n.toNat < 2 ^ 63) (f : UInt64 → Float × Float)
    {k : ℕ} (hk : k < n.toNat) {z : ℂ} {E : ℝ}
    (h : PairApprox (f (UInt64.ofNat k)) z E) : ApproxAt (buildPairs n f) k z E := by
  rw [← (pairs hn f).2 k hk] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

#print axioms pairs
#print axioms pairs_approx

end Library.Numerics.Fourier.Fft
