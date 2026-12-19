module

public import Demos.Navigation.Enclosure

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

namespace Model
noncomputable section

/-- Rows 0 through 2 select the fixes. Rows 3 through 8 are the full
state. Values outside the joint block are immaterial. -/
def coord9 (k : ℕ) : Fin 7 :=
  ⟨(if k < 3 then k else k - 3) % 7, Nat.mod_lt _ (by decide)⟩

def joint (W : Mat 7 7) (r : Array Float) (i j : ℕ) : ℝ :=
  let a := W (coord9 i) (coord9 j)
  if i < 3 ∧ j < 3 then a + realOf r[3*i+j]! else a

def rhs (W : Mat 7 7) (z : Array Float) (i : ℕ) : ℝ :=
  let x := W (coord9 i) 6
  if i < 3 then x - realOf z[i]! else x

def distance (W : Mat 7 7) (r z : Array Float) : ℝ :=
  Gate.Model.quad (joint W r) (rhs W z) 3

/-- Exact real update, using three scalar pivots of the joint system. -/
def corrected (W : Mat 7 7) (r z : Array Float) : Mat 7 7 := fun i j =>
  if i = 6 ∧ j = 6 then W 6 6 - distance W r z
  else if i = 6 then Gate.Model.elimR (joint W r) (rhs W z) 3 (j.val+3)
  else if j = 6 then Gate.Model.elimR (joint W r) (rhs W z) 3 (i.val+3)
  else Gate.Model.elimA (joint W r) 3 (i.val+3) (j.val+3)
end
end Model

private theorem blockIndex : ∀ t : Fin 81,
    let i := t.val.toUInt64 / 9
    let j := t.val.toUInt64 % 9
    (if i < 3 then i else i - 3) = ix (Model.coord9 (t.val/9)) ∧
    (if j < 3 then j else j - 3) = ix (Model.coord9 (t.val%9)) ∧
    ((i < 3 ∧ j < 3) ↔ t.val/9 < 3 ∧ t.val%9 < 3) ∧
    (3*i+j).toNat = 3*(t.val/9)+t.val%9 := by decide +kernel

private theorem rhsIndex : ∀ t : Fin 9,
    (if t.val.toUInt64 < 3 then t.val.toUInt64 else t.val.toUInt64 - 3) =
      ix (Model.coord9 t.val) ∧
    (t.val.toUInt64 < 3 ↔ t.val < 3) ∧ t.val.toUInt64.toNat = t.val := by decide +kernel

theorem correction_inv {W : Mat 7 7} {w : Array Interval} (h : Covers w W)
    (r z : Array Float) :
    Gate.ElimInv (Model.joint W r) (Model.rhs W z) 9 3 (correction w r z) := by
  unfold correction
  apply Gate.reduceBlock_inv
  intro _
  refine ⟨by rw [build_size]; rfl, by rw [build_size], ?_, ?_, zero_pt,
    fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  · intro t ht
    change t < 81 at ht
    obtain ⟨a,b,c,d⟩ := blockIndex ⟨t,ht⟩
    rw [build_get (show t < (81 : UInt64).toNat from ht)]
    simp only [Gate.Model.elimA, Model.joint, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only at a b c d
    simp only [Nat.toUInt64] at a b c d
    simp only [a,b,c,d, show (9 : UInt64).toNat = 9 from rfl]
    split
    · exact encloses_add (h _ _) (binary64_laws.pt _)
    · exact h _ _
  · intro t ht
    change t < 9 at ht
    obtain ⟨a,b,c⟩ := rhsIndex ⟨t,ht⟩
    rw [build_get (show t < (9 : UInt64).toNat from ht)]
    simp only [Gate.Model.elimR, Model.rhs]
    dsimp only at a b c
    simp only [Nat.toUInt64] at a b c
    simp only [b,c]
    simp only [b] at a
    split
    · rename_i ht
      rw [ite_eq_left ht] at a
      rw [a]
      exact encloses_sub (h _ 6) (binary64_laws.pt _)
    · rename_i ht
      rw [ite_eq_right ht] at a
      rw [a]
      exact h _ 6

private theorem trailing : ∀ i j : Fin 7, i ≠ 6 → j ≠ 6 →
    let t := ((ix i + 3) * 9 + ix j + 3).toNat
    t < 81 ∧ t / 9 = i.val + 3 ∧ t % 9 = j.val + 3 := by decide +kernel

/-- The entries consumed after three successful pivots enclose the exact
joint elimination, including the shift of the distance accumulator. -/
theorem posterior_covers {W : Mat 7 7} {w : Array Interval} (h : Covers w W)
    (r z : Array Float) (ok : (correction w r z).status = 0) :
    Covers (posterior w (correction w r z)) (Model.corrected W r z) := by
  obtain ⟨_,_,ha,hr,hd,_⟩ := correction_inv h r z ok
  have rhs (k : Fin 7) (hk : k ≠ 6) :
      Encloses (correction w r z).r[(ix k + 3).toNat]!
        (Gate.Model.elimR (Model.joint W r) (Model.rhs W z) 3 (k.val+3)) := by
    have layout : ∀ i : Fin 7, i ≠ 6 → (ix i + 3).toNat = i.val+3 ∧ i.val+3 < 9 := by
      decide +kernel
    rw [(layout k hk).1]
    exact hr _ (layout k hk).2
  intro i j
  obtain ⟨_,row,col,corner,_,lastI⟩ := index_facts i j
  have lastJ := (index_facts j i).2.2.2.2.2
  unfold posterior at7 Model.corrected
  rw [lookup7 _ i j]
  simp only [row, col, beq_iff_eq, corner, lastI, lastJ]
  split
  · exact encloses_sub (h 6 6) hd
  · rename_i nc
    split
    · rename_i hi
      exact rhs j fun hj => nc ⟨hi,hj⟩
    · rename_i hi
      split
      · exact rhs i hi
      · rename_i hj
        obtain ⟨ht,rw1,rw2⟩ := trailing i j hi hj
        have entry := ha _ ht
        rw [rw1,rw2] at entry
        exact entry

#print axioms correction_inv
#print axioms posterior_covers
end Demos.Navigation
