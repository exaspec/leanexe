module

public import Demos.Navigation.Enclosure
public import Library.Numerics.Interval.Radius

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

/-- The mirrored midpoint and the exact error of that midpoint. -/
noncomputable def centers (a : Array Interval) : Mat 7 7 :=
  fun i j => realOf (mid (sym a (ix i) (ix j)))

noncomputable def errors (a : Array Interval) (W : Mat 7 7) : Mat 7 7 :=
  fun i j => |W i j - centers a i j|

def budget (a : Array Interval) (i : Fin 7) : Interval :=
  LeanExe.loop 7 (point 0.0) fun k acc =>
    let e := sym a (ix i) k
    let d := reach e (mid e)
    if d.status == 0 then add acc (point d.value) else rejected

variable {a : Array Interval} {W : Mat 7 7}

theorem mirror (a : Array Interval) (i j : Fin 7) :
    sym a (ix i) (ix j) = sym a (ix j) (ix i) := by
  have h : ∀ i j : Fin 7, ix i < ix j ∨ ix i = ix j ∨ ix j < ix i := by decide +kernel
  have ne : ∀ i j : Fin 7, ix i < ix j → ¬ ix j < ix i := by decide +kernel
  unfold sym
  rcases h i j with h | h | h
  · rw [ite_eq_left h, ite_eq_right (ne i j h)]
  · rw [h]
  · rw [ite_eq_right (ne j i h), ite_eq_left h]

theorem sym_contains (ha : accepted a = true) (hw : Covers a W) (hs : Wᵀ = W) (i j : Fin 7) :
    Contains (sym a (ix i) (ix j)) (W i j) := by
  unfold sym
  split
  · rw [← show W j i = W i j from congrArg (fun m : Mat 7 7 => m i j) hs]
    exact hw j i (accepted_at ha j i)
  · exact hw i j (accepted_at ha i j)

/-- The computed row sum contains some value at least as large as the
exact row sum of absolute errors. This includes both sources of rounding,
the individual radii and the loop's additions. -/
theorem budget_bound (ha : accepted a = true) (hw : Covers a W) (hs : Wᵀ = W) (i : Fin 7) :
    (budget a i).status = 0 → ∃ y, Contains (budget a i) y ∧ ∑ j, errors a W i j ≤ y := by
  rw [Finset.sum_fin_eq_sum_range]
  let g := fun k => if h : k < 7 then errors a W i ⟨k,h⟩ else 0
  unfold budget
  refine loop_induction (n := 7) (P := fun k v => v.status = 0 →
    ∃ y, Contains v y ∧ ∑ j ∈ Finset.range k, g j ≤ y) ?_ ?_
  · exact fun h => ⟨0, zero_pt h, by simp⟩
  · intro k v hk ih
    change k < 7 at hk
    let j : Fin 7 := ⟨k,hk⟩
    let e := sym a (ix i) (ix j)
    let d := reach e (mid e)
    change (if d.status == 0 then add v (point d.value) else rejected).status = 0 → _
    dsimp only
    split
    · rename_i ok
      intro h
      obtain ⟨sv,sp,sm⟩ := add_sound h
      obtain ⟨y,hy,le⟩ := ih sv
      have c := sym_contains ha hw hs i j
      have r := (reach_sound (a := e) (m := mid e) (beq_iff_eq.mp ok)).2.2 _ c.2.2.2.1 c.2.2.2.2
      refine ⟨_,sm _ _ hy (point_sound sp).2,?_⟩
      rw [Finset.sum_range_succ, show g k = errors a W i j from dite_eq_left hk]
      exact add_le_add le r
    · simp [rejected]

def saved (a : Array Interval) (up : Bool) : Array Float :=
  LeanExe.build 49 fun t =>
    if up then (pad a up)[t.toNat]!.hi else (pad a up)[t.toNat]!.lo

private theorem point_ends {x : Float} (ok : (point x).status = 0) :
    (point x).lo = x ∧ (point x).hi = x := by
  unfold point at *
  split at ok
  · simp_all
  · simp at ok

theorem offdiag (up : Bool) (ok : accepted (pad a up) = true) (i j : Fin 7) (ne : i ≠ j) :
    stored (saved a up) i j = centers a i j := by
  have h := accepted_at ok i j
  unfold stored saved
  rw [lookup7 _ i j]
  unfold at7 at h
  unfold pad at h ⊢
  rw [lookup7 _ i j] at h ⊢
  obtain ⟨_,row,col,_,same,_⟩ := index_facts i j
  simp only [row,col,beq_iff_eq,same,ne,ite_false] at h ⊢
  rw [(point_ends h).1, (point_ends h).2, ite_self]
  rfl

private theorem diag_pad (up : Bool) (i : Fin 7)
    (ha : accepted a = true) (hw : Covers a W) (hs : Wᵀ = W)
    (ok : accepted (pad a up) = true) :
    if up then centers a i i + ∑ j, errors a W i j ≤ stored (saved a up) i i
    else stored (saved a up) i i ≤ centers a i i - ∑ j, errors a W i j := by
  have h := accepted_at ok i i
  unfold stored saved
  rw [lookup7 _ i i]
  unfold at7 at h
  unfold pad at h ⊢
  rw [lookup7 _ i i] at h ⊢
  obtain ⟨_,row,col,_,_,_⟩ := index_facts i i
  simp only [row,col,beq_self_eq_true,ite_true] at h ⊢
  let x := mid (sym a (ix i) (ix i))
  let y := if up then add (point x) (budget a i) else sub (point x) (budget a i)
  let out := if y.status == 0 then point (if up then y.hi else y.lo) else rejected
  change out.status = 0 at h
  change if up then realOf x + ∑ j, errors a W i j ≤ realOf (if up then out.hi else out.lo)
      else realOf (if up then out.hi else out.lo) ≤ realOf x - ∑ j, errors a W i j
  unfold out at h ⊢
  split at h
  · rename_i hy
    rw [ite_eq_left hy]
    have hy' := beq_iff_eq.mp hy
    cases up
    · have e := sub_sound (a := point x) (b := budget a i) hy'
      obtain ⟨b,hb,hb'⟩ := budget_bound ha hw hs i e.2.1
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [(point_ends h).1]
      exact (e.2.2 _ _ (point_sound e.1).2 hb).2.2.2.1.trans (sub_le_sub le_rfl hb')
    · have e := add_sound (a := point x) (b := budget a i) hy'
      obtain ⟨b,hb,hb'⟩ := budget_bound ha hw hs i e.2.1
      simp only [ite_true] at h ⊢
      rw [(point_ends h).2]
      exact (add_le_add le_rfl hb').trans (e.2.2 _ _ (point_sound e.1).2 hb).2.2.2.2
  · simp at h

private theorem diag_order {A B : Mat 7 7}
    (diag : ∀ i, A i i ≤ B i i) (off : ∀ i j, i ≠ j → A i j = B i j) :
    Below A B := by
  intro v
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · subst j
    nlinarith only [mul_le_mul_of_nonneg_right (diag i) (sq_nonneg (v i))]
  · rw [off i j h]

theorem pad_sound (up : Bool) (ha : accepted a = true) (hw : Covers a W)
    (hs : Wᵀ = W) (ok : accepted (pad a up) = true) :
    let B := stored (saved a up)
    Bᵀ = B ∧ (if up then Below W B else Below B W) := by
  have cm (i j : Fin 7) : centers a i j = centers a j i := by
    unfold centers
    rw [mirror a i j]
  have err (i j : Fin 7) : errors a W i j = errors a W j i := by
    unfold errors
    rw [cm i j, show W i j = W j i from congrArg (fun m : Mat 7 7 => m j i) hs]
  have pad := Model.pad_bracket W (centers a) (errors a W) err
    (fun i j => ⟨neg_abs_le _,le_abs_self _⟩)
  constructor
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases h : i = j
    · rw [h]
    rw [offdiag up ok i j h, offdiag up ok j i (Ne.symm h), cm i j]
  · cases up
    · have bound : Below (stored (saved a false))
          (centers a - Matrix.diagonal (fun i => ∑ j, errors a W i j)) := by
        apply diag_order
        · intro i
          rw [Matrix.sub_apply, Matrix.diagonal_apply_eq]
          exact diag_pad false i ha hw hs ok
        · intro i j h
          rw [offdiag false ok i j h, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, sub_zero]
      exact fun v => (bound v).trans (pad.1 v)
    · have bound : Below (centers a + Matrix.diagonal (fun i => ∑ j, errors a W i j))
          (stored (saved a true)) := by
        apply diag_order
        · intro i
          rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
          exact diag_pad true i ha hw hs ok
        · intro i j h
          rw [offdiag true ok i j h, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
      exact fun v => (pad.2 v).trans (bound v)

/-- An accepted finish preserves a symmetric bracket when each
endpoint evaluation covers its real matrix. -/
theorem finish_sound {L U : Mat 7 7} {l u : Array Interval}
    (old : Track) (verdict : UInt64) (d : Interval)
    (lo : Covers l L) (hi : Covers u U) (sl : Lᵀ = L) (su : Uᵀ = U)
    (br : Model.Bracket L W U) :
    let s := finish old l u verdict d
    s.status = 0 → (stored s.lower)ᵀ = stored s.lower ∧
      (stored s.upper)ᵀ = stored s.upper ∧ Model.Bracket (stored s.lower) W (stored s.upper) := by
  unfold finish
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have a := pad_sound false h.1.1.1 lo sl h.1.2
    have b := pad_sound true h.1.1.2 hi su h.2
    exact fun _ => ⟨a.1,b.1, fun v => (a.2 v).trans (br.1 v), fun v => (br.2 v).trans (b.2 v)⟩
  · simp

#print axioms finish_sound
#print axioms pad_sound
#print axioms offdiag
#print axioms budget_bound
end Demos.Navigation
