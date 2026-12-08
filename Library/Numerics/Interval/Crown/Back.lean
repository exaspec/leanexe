module

public import Library.Numerics.Interval.Crown.Step

@[expose] public section

/-!
The two backward steps and the relaxations.  `backAffine_sound` takes an upper functional of the
preactivations of map `k` to one of layer `k`, and `backTanh_sound` one of the values `tanh y` of a
hidden layer to one of `y`, given relaxations that hold on the boxes of `y`; `relaxAt_facts` gives
such relaxations whenever `relaxStatus` reports 0.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset
open scoped Matrix

theorem fin_range_sum {N : ℕ} (f : ℕ → ℝ) : ∑ j : Fin N, f j = ∑ j ∈ range N, f j :=
  Fin.sum_univ_eq_sum_range f N

/-- **The affine step**: `pᵀ (W z + b) ≤ d' - d + p'ᵀ z` with a bound of the rounding added to
`d'`. -/
theorem backAffine_sound {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    (hD : Dims ns) {k : ℕ} (hk : k < depth ns)
    (hf : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits)
    {S : Back} (hp : S.p.size = dim ns (k + 1))
    (h : (backAffine W b ns lo hi (UInt64.ofNat k) S).status = 0) :
    (backAffine W b ns lo hi (UInt64.ofNat k) S).p.size = dim ns k ∧
      Finite (backAffine W b ns lo hi (UInt64.ofNat k) S).d.toBits ∧
      (∀ j < dim ns k, Finite (backAffine W b ns lo hi (UInt64.ofNat k) S).p[j]!.toBits) ∧
      ∀ v, InBox lo hi (dim ns 0) v →
        value S.d.toBits + ∑ i ∈ range (dim ns (k + 1)), val S.p i * preact W b ns v k i ≤
          value (backAffine W b ns lo hi (UInt64.ofNat k) S).d.toBits +
            ∑ j ∈ range (dim ns k), val (backAffine W b ns lo hi (UInt64.ofNat k) S).p j *
              act W b ns v k j := by
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  have d1 := hD.lt (k + 1)
  have d2 := hD.lt k
  unfold backAffine at h ⊢
  rw [ek1_toNat hk1, ek_toNat hk1] at h ⊢
  dsimp only at h ⊢
  set Wt := weightsT W ns (UInt64.ofNat k) with hWt
  set bk := biases b ns (UInt64.ofNat k) with hbk
  set M := (if UInt64.ofNat k == 0 then mags lo hi ns[k]! else
    LeanExe.build ns[k]! fun _ => (1.0 : Float)) with hM
  have Msize : M.size = ns[k]!.toNat := by
    rw [hM]; split <;> simp [mags, LeanExe.Dialect.build_size]
  obtain ⟨sQ, sB, psize, fd, fp, main⟩ := advance_sound Msize h
  refine ⟨psize, fd, fp, fun v hv => ?_⟩
  -- the exact coefficients `Wᵀ p`
  have hWts : Wt.size = dim ns k * dim ns (k + 1) := weightsT_size hD hk1
  obtain ⟨-, -, -, -, memQ⟩ := intervalMatVec_sound (by rw [hWts]; nlinarith)
    (by rw [hp]; omega) (by rw [hp]; omega) sQ
  have hzp : (vec (dim ns (k + 1)) S.p) ∈
      Set.Icc (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) := ⟨le_refl _, le_refl _⟩
  have hq := memQ _ hzp
  set q : ℕ → ℝ := fun j => ∑ i ∈ range (dim ns (k + 1)), wt W ns k i j * val S.p i with hq_def
  have qmem : ∀ j < dim ns k, val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j ≤ q j ∧
      q j ≤ val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j := fun j hj => by
    have e : (mat (dim ns k) (dim ns (k + 1)) Wt *ᵥ vec (dim ns (k + 1)) S.p) ⟨j, hj⟩ = q j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_congr rfl (fun i _ => by rw [mat_weightsT hD hk1 ⟨j, hj⟩ i])]
      exact fin_range_sum (fun i => wt W ns k i j * val S.p i)
    exact ⟨(hq.1 ⟨j, hj⟩).trans (le_of_eq e), (le_of_eq e.symm).trans (hq.2 ⟨j, hj⟩)⟩
  -- the exact constant `pᵀ b`
  have hbks : bk.size = dim ns (k + 1) := biases_size hk1
  obtain ⟨-, hBc⟩ := intervalDot_sound (by rw [hp]; omega) (by rw [hbks]; omega)
    (by rw [hbks]; omega) sB
  have hc := hBc (vec S.p.size bk) ⟨le_refl _, le_refl _⟩
  rw [dot_range S.p bk hp] at hc
  obtain ⟨-, -, -, -, cup⟩ := hc
  have cval : ∑ j ∈ range (dim ns (k + 1)), val S.p j * val bk j =
      ∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i :=
    Finset.sum_congr rfl fun i hi => by rw [biases_val hD hk1 (mem_range.mp hi)]
  rw [cval] at cup
  -- the magnitudes of layer `k`
  have hz : ∀ j < ns[k]!.toNat, |act W b ns v k j| ≤ val M j := fun j hj => by
    rw [hM]
    by_cases k0 : k = 0
    · subst k0
      rw [ite_eq_left (by decide)]
      exact mags_bound hj (hf j hj).1 (hf j hj).2 (hv j hj).1 (hv j hj).2
    · have hne : (UInt64.ofNat k == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro he
        have := congrArg UInt64.toNat he
        rw [ek_toNat hk1] at this; exact k0 this
      rw [hne, ite_eq_right (by decide), ones_val hj]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [act_succ, ite_eq_left (by omega)]
      exact abs_tanh_le_one _
  have key := main q (act W b ns v k) (∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i)
    qmem cup hz
  have swap := affine_swap (dim ns (k + 1)) (dim ns k) (fun i => val S.p i) (bs b ns k)
    (act W b ns v k) (wt W ns k)
  have epre : ∑ i ∈ range (dim ns (k + 1)), val S.p i * preact W b ns v k i =
      ∑ j ∈ range (dim ns k), q j * act W b ns v k j +
        ∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i := by
    unfold preact
    rw [swap]
  rw [epre]
  rw [dim_eq] at key
  linarith

/-- The value of the slope or intercept that the sign of `p` selects. -/
theorem sel_val {p x y : Float} (fp : Finite p.toBits) :
    value (if 0.0 ≤ p then x else y).toBits =
      if 0 ≤ value p.toBits then value x.toBits else value y.toBits := by
  have e := le_iff_value zero_lit_value.1 fp
  rw [zero_lit_value.2] at e
  by_cases h : (0.0 : Float) ≤ p
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mpr h'))]

/-- **The tanh step**: `pᵀ tanh y ≤ d' - d + p'ᵀ y` for `y` in the boxes on which the relaxations
hold, with a bound of the rounding added to `d'`. -/
theorem backTanh_sound {R : Array Relax} {Y : IntervalVec} {m : UInt64} {S : Back}
    (hp : S.p.size = m.toNat) (hpf : ∀ i < m.toNat, Finite S.p[i]!.toBits)
    (hY : ∀ i < m.toNat, Finite Y.lo[i]!.toBits ∧ Finite Y.hi[i]!.toBits)
    (hR : ∀ i < m.toNat, Relaxes (val Y.lo i) (val Y.hi i) (value R[i]!.aL.toBits)
      (value R[i]!.bL.toBits) (value R[i]!.aU.toBits) (value R[i]!.bU.toBits))
    (h : (backTanh R Y m S).status = 0) :
    (backTanh R Y m S).p.size = m.toNat ∧ Finite (backTanh R Y m S).d.toBits ∧
      (∀ i < m.toNat, Finite (backTanh R Y m S).p[i]!.toBits) ∧
      ∀ y : ℕ → ℝ, (∀ i < m.toNat, val Y.lo i ≤ y i ∧ y i ≤ val Y.hi i) →
        value S.d.toBits + ∑ i ∈ range m.toNat, val S.p i * Real.tanh (y i) ≤
          value (backTanh R Y m S).d.toBits +
            ∑ i ∈ range m.toNat, val (backTanh R Y m S).p i * y i := by
  unfold backTanh at h ⊢
  dsimp only at h ⊢
  set a := LeanExe.build m fun i =>
    if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.aU else R[i.toNat]!.aL with ha
  set c := LeanExe.build m fun i =>
    if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.bU else R[i.toNat]!.bL with hc
  set rows := LeanExe.build m fun i => dotTerm S.p[i.toNat]! a[i.toNat]! a[i.toNat]! with hrows
  have Msize : (mags Y.lo Y.hi m).size = m.toNat := by simp [mags, LeanExe.Dialect.build_size]
  obtain ⟨sQ, sB, psize, fd, fp, main⟩ := advance_sound Msize h
  refine ⟨psize, fd, fp, fun y hy => ?_⟩
  have aval : ∀ i < m.toNat, val a i = if 0 ≤ val S.p i then value R[i]!.aU.toBits
      else value R[i]!.aL.toBits := fun i hi => by
    unfold val
    rw [ha, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
    exact sel_val (hpf i hi)
  have cval : ∀ i < m.toNat, val c i = if 0 ≤ val S.p i then value R[i]!.bU.toBits
      else value R[i]!.bL.toBits := fun i hi => by
    unfold val
    rw [hc, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
    exact sel_val (hpf i hi)
  -- the exact coefficients `p a`
  obtain ⟨c0, -, c2, -⟩ := collect_spec rows m
  have hall := c0.mp sQ
  obtain ⟨-, -, ends⟩ := c2 sQ
  have erow : ∀ i < m.toNat, rows[i]! = dotTerm S.p[i]! a[i]! a[i]! := fun i hi => by
    rw [hrows, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
  have qmem : ∀ i < m.toNat, val (collect rows m).lo i ≤ val S.p i * val a i ∧
      val S.p i * val a i ≤ val (collect rows m).hi i := fun i hi => by
    have hs := hall i hi
    rw [erow i hi] at hs
    obtain ⟨-, -, -, l1, u1⟩ := dotTerm_contains hs (z := val a i) le_rfl le_rfl
    obtain ⟨el, eh⟩ := ends i hi
    rw [erow i hi] at el eh
    unfold val at *
    rw [el, eh]
    exact ⟨l1, u1⟩
  -- the exact constant `pᵀ c`
  have csize : c.size = m.toNat := by rw [hc, LeanExe.Dialect.build_size]
  obtain ⟨-, hBc⟩ := intervalDot_sound (by rw [hp]; exact m.toNat_lt)
    (by rw [csize]; exact m.toNat_lt) (by rw [csize]; exact m.toNat_lt) sB
  have hcc := hBc (vec S.p.size c) ⟨le_refl _, le_refl _⟩
  rw [dot_range S.p c hp] at hcc
  obtain ⟨-, -, -, -, cup⟩ := hcc
  have hz : ∀ i < m.toNat, |y i| ≤ val (mags Y.lo Y.hi m) i := fun i hi =>
    mags_bound hi (hY i hi).1 (hY i hi).2 (hy i hi).1 (hy i hi).2
  have key := main (fun i => val S.p i * val a i) y
    (∑ i ∈ range m.toNat, val S.p i * val c i) qmem cup hz
  have hrel := relax_sum m.toNat (fun i => val S.p i) y (fun i => val Y.lo i) (fun i => val Y.hi i)
    (fun i => value R[i]!.aL.toBits) (fun i => value R[i]!.bL.toBits)
    (fun i => value R[i]!.aU.toBits) (fun i => value R[i]!.bU.toBits) hR hy
  have e1 : ∑ i ∈ range m.toNat, val S.p i * (if 0 ≤ val S.p i then value R[i]!.aU.toBits
      else value R[i]!.aL.toBits) * y i = ∑ i ∈ range m.toNat, val S.p i * val a i * y i :=
    Finset.sum_congr rfl fun i hi => by rw [aval i (mem_range.mp hi)]
  have e2 : ∑ i ∈ range m.toNat, val S.p i * (if 0 ≤ val S.p i then value R[i]!.bU.toBits
      else value R[i]!.bL.toBits) = ∑ i ∈ range m.toNat, val S.p i * val c i :=
    Finset.sum_congr rfl fun i hi => by rw [cval i (mem_range.mp hi)]
  rw [e1, e2] at hrel
  linarith

end Library.Numerics.Interval.Crown
