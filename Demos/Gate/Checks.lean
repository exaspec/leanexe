module

public import Demos.Gate.EliminationProof

@[expose] public section

/-! Input checks shared by the gate and the navigation filter. -/
namespace Demos.Gate
open Library.Numerics.Interval
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-- The real matrix of the `d × d` values of `s` in row-major order, and zero outside. -/
noncomputable def matOf (s : Array Float) (d : ℕ) : ℕ → ℕ → ℝ :=
  fun i j => if i < d ∧ j < d then value (s[i * d + j]!).toBits else 0

/-- The real vector of the values of `nu`. -/
noncomputable def vecOf (nu : Array Float) : ℕ → ℝ := fun i => value (nu[i]!).toBits

/-! ### Checks of the input -/

theorem allFinite_sound {xs : Array Float} {n : UInt64} (h : allFinite xs n = true) :
    ∀ i < n.toNat, Finite (xs[i]!).toBits := by
  unfold allFinite at h
  refine LeanExe.Dialect.loop_induction (n := n) (init := true)
    (P := fun k (ok : Bool) => ok = true → ∀ i < k, Finite (xs[i]!).toBits)
    (fun _ i hi => absurd hi (Nat.not_lt_zero i)) ?_ h
  intro k ok hk ih hs i hi
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by have := toNat_lt64 n; omega)
  simp only [Bool.and_eq_true] at hs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
  · exact ih hs.1 i hi
  · rw [hk'] at hs
    rw [hi]
    exact (finite_iff _).mp hs.2

theorem symmetric_sound {s : Array Float} {d : UInt64} (hd : d.toNat ≤ 64)
    (hfin : ∀ t < d.toNat * d.toNat, Finite (s[t]!).toBits) (h : symmetric s d = true) :
    Model.Symm (matOf s d.toNat) := by
  have hdd : (d * d).toNat = d.toNat * d.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by nlinarith)]
  have key : ∀ t < d.toNat * d.toNat,
      value (s[t]!).toBits = value (s[t % d.toNat * d.toNat + t / d.toNat]!).toBits := by
    unfold symmetric at h
    rw [← hdd]
    refine LeanExe.Dialect.loop_induction (n := d * d) (init := true)
      (P := fun k (ok : Bool) => ok = true → ∀ t < k,
        value (s[t]!).toBits = value (s[t % d.toNat * d.toNat + t / d.toNat]!).toBits)
      (fun _ i hi => absurd hi (Nat.not_lt_zero i)) ?_ h
    intro k ok hk ih hs t ht
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by have := toNat_lt64 (d * d); omega)
    have hdpos : 0 < d.toNat := by
      rcases Nat.eq_zero_or_pos d.toNat with h0 | h0
      · rw [hdd, h0] at hk; omega
      · exact h0
    have hk2 : k < d.toNat * d.toNat := by rw [← hdd]; exact hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
    · exact ih hs.1.1 t ht
    · rw [ht]
      have hidx : (UInt64.ofNat k % d * d + UInt64.ofNat k / d).toNat =
          k % d.toNat * d.toNat + k / d.toNat := by
        have hm := Nat.mod_lt k hdpos
        have hq := Nat.div_lt_of_lt_mul hk2
        rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, hk',
          Nat.mod_eq_of_lt (a := k % d.toNat * d.toNat) (by nlinarith),
          Nat.mod_eq_of_lt (by nlinarith)]
      rw [hk', hidx] at hs
      obtain ⟨⟨-, h1⟩, h2⟩ := hs
      obtain ⟨hq, hm, -⟩ := div_mod_index hdpos hk2
      have f1 := hfin k hk2
      have f2 := hfin (k % d.toNat * d.toNat + k / d.toNat) (by nlinarith)
      exact le_antisymm ((le_iff_value f1 f2).mp h1) ((le_iff_value f2 f1).mp h2)
  intro i j
  unfold matOf
  by_cases hij : i < d.toNat ∧ j < d.toNat
  · rw [ite_eq_left hij, ite_eq_left ⟨hij.2, hij.1⟩]
    have := key (i * d.toNat + j) (by nlinarith)
    rwa [index_mod hij.2, index_div hij.2] at this
  · rw [ite_eq_right hij, ite_eq_right fun h => hij ⟨h.2, h.1⟩]

end Demos.Gate
