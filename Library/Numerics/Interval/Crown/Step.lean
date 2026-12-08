module

public import Library.Numerics.Interval.Crown.Forward
public import Library.Numerics.Interval.AffineForms.Checks
public import Library.Numerics.Interval.AffineForms.Proof
public import Library.Numerics.Interval.Relaxation.Proof
public import Library.Numerics.Interval.Cells.Steps

@[expose] public section

/-!
The backward steps of `crownBound`.  `advance_sound` bounds the rounding of a step: with exact
coefficients `q` in the intervals `Q`, an exact constant `c` at most `B.hi`, and values `|zⱼ| ≤ Mⱼ`,
`d + c + qᵀ z ≤ d' + p'ᵀ z` for the floats `p' = mid Q` and the upward-rounded `d'`, from
`offset_sound` of the affine forms and `intervalDot_sound` of the interval dot product.
`backAffine_sound` and `backTanh_sound` supply `q` and `c` for an affine map, from
`intervalMatVec_sound` and `affine_swap`, and for tanh, from `dotTerm_contains` and `relax_sum`;
`relaxAt_facts` gives the relaxations' global inequality from `tanhRelax_spec` and `tanhCheck_spec`
of the relaxation family.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset
open scoped Matrix

theorem dot_range {n : ℕ} (w z : Array Float) (hw : w.size = n) :
    vec w.size w ⬝ᵥ vec w.size z = ∑ j ∈ range n, val w j * val z j := by
  subst hw
  simp only [dotProduct, vec]
  exact Fin.sum_univ_eq_sum_range (fun j => val w j * val z j) _

/-- **The rounding term.** -/
theorem advance_sound {d : Float} {Q : IntervalVec} {B : Interval} {M : Array Float} {n : UInt64}
    (hM : M.size = n.toNat) (h : (advance d Q B M n).status = 0) :
    Q.status = 0 ∧ B.status = 0 ∧ (advance d Q B M n).p.size = n.toNat ∧
      Finite (advance d Q B M n).d.toBits ∧
      (∀ j < n.toNat, Finite (advance d Q B M n).p[j]!.toBits) ∧
      ∀ (q z : ℕ → ℝ) (c : ℝ), (∀ j < n.toNat, val Q.lo j ≤ q j ∧ q j ≤ val Q.hi j) →
        c ≤ value B.hi.toBits → (∀ j < n.toNat, |z j| ≤ val M j) →
        value d.toBits + c + ∑ j ∈ range n.toNat, q j * z j ≤
          value (advance d Q B M n).d.toBits +
            ∑ j ∈ range n.toNat, val (advance d Q B M n).p j * z j := by
  unfold advance at h ⊢
  by_cases c1 : (Q.status == 0 && B.status == 0) = true
  · rw [ite_eq_left c1] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at c1
    by_cases c2 : allAccepted (offsets Q (mids Q n) n) n = true
    · rw [ite_eq_left c2] at h ⊢
      dsimp only at h ⊢
      set p' := mids Q n with hp'
      set D := offsets Q p' n with hD
      set e := LeanExe.build n fun j => bound D[j.toNat]! with he
      set C := intervalDot e M M with hC
      set s := outAdd true d B.hi with hs
      by_cases c3 : (C.status == 0 && s.status == 0) = true
      · rw [ite_eq_left c3] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at c3
        by_cases c4 : (outAdd true s.value C.hi).status = 0
        · rw [ite_eq_left (by simpa using c4)] at h ⊢
          dsimp only
          have hacc := allAccepted_iff.mp c2
          have eD : ∀ j < n.toNat, D[j]! = offset Q.lo[j]! Q.hi[j]! p'[j]! := fun j hj => by
            rw [hD, offsets, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
          have ee : ∀ j < n.toNat, e[j]! = bound D[j]! := fun j hj => by
            rw [he, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
          have off : ∀ j < n.toNat, Finite p'[j]!.toBits ∧ ∀ y, val Q.lo j ≤ y → y ≤ val Q.hi j →
              |y - val p' j| ≤ val e j := fun j hj => by
            have hs' := hacc j hj
            rw [eD j hj] at hs'
            obtain ⟨-, -, -, fx, -, hb⟩ := offset_sound hs'
            refine ⟨fx, fun y y1 y2 => ?_⟩
            unfold val
            rw [ee j hj, eD j hj]
            exact hb y y1 y2
          have esize : e.size = n.toNat := by rw [he, LeanExe.Dialect.build_size]
          obtain ⟨-, hCc⟩ := intervalDot_sound (by rw [esize]; exact n.toNat_lt)
            (by rw [hM]; exact n.toNat_lt) (by rw [hM]; exact n.toNat_lt) c3.1
          have hdot := hCc (vec e.size M) ⟨le_refl _, le_refl _⟩
          rw [dot_range e M esize] at hdot
          obtain ⟨-, -, -, -, Cup⟩ := hdot
          obtain ⟨-, -, fs, ss, -⟩ := Cells.add_step c3.2
          obtain ⟨-, -, ft, st, -⟩ := Cells.add_step c4
          simp only [ite_true] at ss st
          refine ⟨c1.1, c1.2, by rw [hp', mids, LeanExe.Dialect.build_size], ft,
            fun j hj => (off j hj).1, fun q z c hq hc hz => ?_⟩
          have hch := charge_sum n.toNat q (fun j => val p' j) (fun j => val e j) (fun j => val M j)
            z (fun j hj => (off j hj).2 (q j) (hq j hj).1 (hq j hj).2) hz
          have : ∑ j ∈ range n.toNat, val e j * val M j ≤ value C.hi.toBits := Cup
          linarith
        · rw [ite_eq_right (by simpa using c4)] at h
          exact absurd h (by decide)
      · rw [ite_eq_right c3] at h
        exact absurd h (by decide)
    · rw [ite_eq_right c2] at h
      exact absurd h (by decide)
  · rw [ite_eq_right c1] at h
    exact absurd h (by decide)

/-- The magnitude bound of an interval of finite ends holds every point of it. -/
theorem mags_bound {lo hi : Array Float} {n : UInt64} {j : ℕ} (hj : j < n.toNat)
    (fl : Finite lo[j]!.toBits) (fh : Finite hi[j]!.toBits) {y : ℝ} (h1 : val lo j ≤ y)
    (h2 : y ≤ val hi j) : |y| ≤ val (mags lo hi n) j := by
  unfold val at *
  unfold mags
  rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
  unfold bound
  obtain ⟨fn, vn⟩ := neg_value fl
  obtain ⟨-, vm⟩ := fmax_value fn fh
  show |y| ≤ value (fmax (-lo[j]!) hi[j]!).toBits
  rw [vm, vn, abs_le]
  constructor
  · have := le_max_left (-value lo[j]!.toBits) (value hi[j]!.toBits); linarith
  · exact h2.trans (le_max_right _ _)

theorem ones_val {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    val (LeanExe.build n fun _ => (1.0 : Float)) j = 1 := by
  unfold val
  rw [LeanExe.Dialect.build_get hj, one_value.2]

end Library.Numerics.Interval.Crown
