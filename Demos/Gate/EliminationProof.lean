module

public import Demos.Gate.Elimination
public import Demos.Gate.GateProgram
public import LeanExe.Dialect.Lemmas
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

/-! Entry enclosures after any prefix of the elimination. Neither the
chi-square distribution nor invertibility of the full matrix is required. -/
namespace Demos.Gate
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric

set_option exponentiation.threshold 4096

theorem ofNat_toNat {k : ℕ} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

theorem toNat_lt64 (n : UInt64) : n.toNat < 2 ^ 64 := n.toNat_lt_size

theorem div_mod_index {t d : ℕ} (hd : 0 < d) (ht : t < d * d) :
    t / d < d ∧ t % d < d ∧ t / d * d + t % d = t := by
  refine ⟨Nat.div_lt_of_lt_mul ht, Nat.mod_lt _ hd, ?_⟩
  rw [Nat.mul_comm]
  exact Nat.div_add_mod t d

theorem index_div {i j d : ℕ} (hj : j < d) : (i * d + j) / d = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]

theorem index_mod {i j d : ℕ} (hj : j < d) : (i * d + j) % d = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ### The elimination -/

theorem elimA_succ_of_not {S : ℕ → ℕ → ℝ} {k i j : ℕ} (h : ¬ (k < i ∧ k < j)) :
    Model.elimA S (k + 1) i j = Model.elimA S k i j := by
  simp only [Model.elimA, ite_eq_right h]

theorem elimR_succ_of_not {S : ℕ → ℕ → ℝ} {ν : ℕ → ℝ} {k i : ℕ} (h : ¬ k < i) :
    Model.elimR S ν (k + 1) i = Model.elimR S ν k i := by
  simp only [Model.elimR, ite_eq_right h]

theorem quad_nonneg {S : ℕ → ℕ → ℝ} {ν : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ m < k, 0 < Model.elimA S m m m) → 0 ≤ Model.quad S ν k
  | 0, _ => le_rfl
  | k + 1, h => by
    simp only [Model.quad]
    have := h k (by omega)
    have := quad_nonneg (S := S) (ν := ν) (k := k) fun m hm => h m (by omega)
    have : 0 ≤ Model.elimR S ν k k * Model.elimR S ν k k / Model.elimA S k k k :=
      div_nonneg (mul_self_nonneg _) (h k (by omega)).le
    linarith

/-- The word index `i·d + j` of two words below `d ≤ 64`. -/
theorem word_index {I J d : UInt64} (hd : d.toNat ≤ 64) (hi : I.toNat < d.toNat)
    (hj : J.toNat < d.toNat) : (I * d + J).toNat = I.toNat * d.toNat + J.toNat := by
  have : I.toNat * d.toNat < 4096 := by nlinarith
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- After `k` steps, each accepted entry of the state contains the entry of the real
elimination, and the pivots so far are positive. -/
def ElimInv (S : ℕ → ℕ → ℝ) (ν : ℕ → ℝ) (d k : ℕ) (e : Elim) : Prop :=
  e.status = 0 → e.a.size = d * d ∧ e.r.size = d ∧
    (∀ t < d * d, Encloses e.a[t]! (Model.elimA S k (t / d) (t % d))) ∧
    (∀ i < d, Encloses e.r[i]! (Model.elimR S ν k i)) ∧
    Encloses e.acc (Model.quad S ν k) ∧ ∀ m < k, 0 < Model.elimA S m m m

theorem elimStep_inv {S : ℕ → ℕ → ℝ} {ν : ℕ → ℝ} {d : UInt64} {k : ℕ} (hd : d.toNat ≤ 64)
    (hk : k < d.toNat) {e : Elim} (he : ElimInv S ν d.toNat k e) :
    ElimInv S ν d.toNat (k + 1) (elimStep d (UInt64.ofNat k) e) := by
  intro hs
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have hdpos : 0 < d.toNat := by omega
  have hdd : (d * d).toNat = d.toNat * d.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by nlinarith)]
  unfold elimStep at hs ⊢
  by_cases g1 : (e.status == 0) = true
  · rw [ite_eq_left g1] at hs ⊢
    obtain ⟨hsa, hsr, ha, hr, hacc, hpiv⟩ := he (beq_iff_eq.mp g1)
    simp only at hs ⊢
    have hpi : (UInt64.ofNat k * d + UInt64.ofNat k).toNat = k * d.toNat + k := by
      rw [word_index hd (by rw [hk']; exact hk) (by rw [hk']; exact hk), hk']
    rw [hpi] at hs ⊢
    by_cases g2 : ((e.a[k * d.toNat + k]!).status == 0 && 0.0 < (e.a[k * d.toNat + k]!).lo) = true
    · rw [ite_eq_left g2] at hs ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g2
      set p := e.a[k * d.toNat + k]! with hp_def
      have hp : Encloses p (Model.elimA S k k k) := by
        have := ha (k * d.toNat + k) (by nlinarith)
        rwa [index_div hk, index_mod hk] at this
      have hpc := hp g2.1
      have hpos : 0 < Model.elimA S k k k := by
        have := (lt_iff_value zero_lit_value.1 hpc.2.1).mp g2.2
        rw [zero_lit_value.2] at this
        exact lt_of_lt_of_le this hpc.2.2.2.1
      refine ⟨by rw [LeanExe.Dialect.build_size, hdd], by rw [LeanExe.Dialect.build_size], ?_, ?_,
        ?_, ?_⟩
      · intro t ht
        rw [LeanExe.Dialect.build_get (by rw [hdd]; exact ht)]
        have htn : (UInt64.ofNat t).toNat = t := ofNat_toNat (by nlinarith)
        obtain ⟨hq, hm, hqm⟩ := div_mod_index hdpos ht
        have hI : (UInt64.ofNat t / d).toNat = t / d.toNat := by rw [UInt64.toNat_div, htn]
        have hJ : (UInt64.ofNat t % d).toNat = t % d.toNat := by rw [UInt64.toNat_mod, htn]
        have hik : (UInt64.ofNat t / d * d + UInt64.ofNat k).toNat = t / d.toNat * d.toNat + k := by
          rw [word_index hd (by rw [hI]; exact hq) (by rw [hk']; exact hk), hI, hk']
        have hjk : (UInt64.ofNat t % d * d + UInt64.ofNat k).toNat = t % d.toNat * d.toNat + k := by
          rw [word_index hd (by rw [hJ]; exact hm) (by rw [hk']; exact hk), hJ, hk']
        rw [hik, hjk, htn]
        by_cases g3 : (UInt64.ofNat k < UInt64.ofNat t / d && UInt64.ofNat k < UInt64.ofNat t % d) = true
        · rw [ite_eq_left g3]
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hk', hI,
            hJ] at g3
          rw [Model.elimA_succ g3.1 g3.2]
          have h1 := ha t ht
          have h2 := ha (t / d.toNat * d.toNat + k) (by nlinarith)
          have h3 := ha (t % d.toNat * d.toNat + k) (by nlinarith)
          rw [index_div hk, index_mod hk] at h2 h3
          exact encloses_sub h1 (encloses_mul (encloses_div h2 hp) h3)
        · rw [ite_eq_right g3]
          have g3' : ¬ (k < t / d.toNat ∧ k < t % d.toNat) := by
            intro hc
            apply g3
            simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hk', hI, hJ]
            exact hc
          rw [elimA_succ_of_not g3']
          exact ha t ht
      · intro i hi
        rw [LeanExe.Dialect.build_get hi]
        have hin : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
        have hik : (UInt64.ofNat i * d + UInt64.ofNat k).toNat = i * d.toNat + k := by
          rw [word_index hd (by rw [hin]; exact hi) (by rw [hk']; exact hk), hin, hk']
        rw [hik, hin, hk']
        by_cases g3 : UInt64.ofNat k < UInt64.ofNat i
        · rw [ite_eq_left g3]
          have g3' : k < i := by rw [UInt64.lt_iff_toNat_lt, hk', hin] at g3; exact g3
          rw [Model.elimR_succ g3']
          have h2 := ha (i * d.toNat + k) (by nlinarith)
          rw [index_div hk, index_mod hk] at h2
          exact encloses_sub (hr i hi) (encloses_mul (encloses_div h2 hp) (hr k hk))
        · rw [ite_eq_right g3]
          have g3' : ¬ k < i := by rw [UInt64.lt_iff_toNat_lt, hk', hin] at g3; exact g3
          rw [elimR_succ_of_not g3']
          exact hr i hi
      · simp only [Model.quad]
        rw [hk']
        have sqk := encloses_mul (encloses_abs (hr k hk)) (encloses_abs (hr k hk))
        rw [abs_mul_abs_self] at sqk
        exact encloses_add hacc (encloses_div sqk hp)
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
        · exact hpiv m hm
        · rw [hm]
          exact hpos
    · rw [ite_eq_right g2] at hs
      exact absurd hs (by simp)
  · rw [ite_eq_right g1] at hs
    exact absurd hs (by simpa using g1)

/-- An accepted prefix eliminates only the leading block. No assumption
is made on the remaining pivots, so a singular posterior is allowed. -/
theorem reduceBlock_inv {S : ℕ → ℕ → ℝ} {ν : ℕ → ℝ} {d m : UInt64} {e : Elim}
    (init : ElimInv S ν d.toNat 0 e) :
    ElimInv S ν d.toNat m.toNat (reduceBlock d m e) := by
  unfold reduceBlock
  split
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at ok
    have hd : d.toNat ≤ 64 := ok.1.1.2
    have hm := ok.1.1.1
    exact LeanExe.Dialect.loop_induction (P := fun k a => ElimInv S ν d.toNat k a)
      init (fun _ _ hk ih => elimStep_inv hd (lt_of_lt_of_le hk hm) ih)
  · intro h
    simp at h

#print axioms reduceBlock_inv
end Demos.Gate
