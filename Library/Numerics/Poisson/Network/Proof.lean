module

public import Library.Numerics.Poisson.Network.Real
public import Library.Numerics.Interval.Jets.TanhProof
public import Library.Numerics.Poisson.Rectangle.Checker.Proof

@[expose] public section

/-!
The network checker against `CheckSpecNet`.  The jet `(X, 1, 0)` of the identity encloses `id` on
every cell on which `X` contains every point (`idJet_on`).  The jet family's relations then give
the enclosure for each neuron (`neuron_on`) and for the loop that adds the neurons to the constant
`d` (`netJet_on`): an accepted jet of the network encloses `net c w b d` on the cell, so
its second-derivative interval contains `v''` at every point of the cell (`JetOn.deriv2_mem`).
With the polynomial family's `hornerI_encloses` for the forcing, the residual interval contains
`-v''(t) - a(t)`, and its `slope` bounds the residual on the cell (`cellResidual_sound`).  The
cells cover `[0, L]` (`mesh_cover` of the rectangle checker), the loop of the cells keeps the
largest bound (`maxLoop`), the jets on the point cells bound the boundary errors
(`endGap_sound`), `finish_bounds` of the polynomial checker bounds the result, and from these
bounds the Poisson family's `poisson_stability`, with the network regular (`net_regular`), bounds
the distance to the exact solution in `poissonNetCheck_sound` of `Accept.lean`.
-/

namespace Library.Numerics.Poisson.Network

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Interval.Cells (val cover size_word idx idx1 slope zero_le_iff)
open LeanExe.Dialect
open Library.Numerics.Polynomial (poly encloses_point hornerI hornerI_encloses)
open Library.Numerics.Poisson.Checker (Report cf finish slope_bound coeffsOk_iff meshOk_iff
  finish_bounds)
open Library.Numerics.Poisson.Rectangle.Checker (Mesh maxLoop mesh_cover make_encloses
  cell_bounded positive_iff)

/-! ### Jets of the network -/

theorem jetOn_congr {J : Jet2} {l r : ℝ} {f g : ℝ → ℝ} (h : JetOn J l r f) (e : ∀ t, f t = g t) :
    JetOn J l r g := by
  rw [← funext e]; exact h

theorem accepted_of_valid {J : Jet2} (h : JetValid J) : Accepted J :=
  ⟨h.1.1, h.2.1.1, h.2.2.1⟩

theorem jetConst_on {c : Float} (h : Accepted (jetConst c)) (l r : ℝ) :
    JetOn (jetConst c) l r fun _ => value c.toBits :=
  ((jetConst_sound c).2.2 h).2.2.2.2.2.2 l r

theorem contains_one : Contains (point 1.0) 1 :=
  encloses_one (by rw [point_eq_of one_value.1])

/-- The jet of the identity encloses `id` on a cell on which `X` contains every point. -/
theorem idJet_on {X : Interval} {l r : ℝ} (hX : ∀ t ∈ Icc l r, Contains X t) :
    JetOn (idJet X) l r id :=
  ⟨fun _ => 1, fun _ => 0, fun t ht => ⟨Filter.Eventually.of_forall fun y => hasDerivAt_id y,
    hasDerivAt_const t 1, hX t ht, contains_one, contains_zero⟩⟩

/-- An accepted jet of a neuron encloses `t ↦ c tanh(w t + b)` on every cell on which `T` encloses
the identity. -/
theorem neuron_on {c w b : Float} {T : Jet2} {l r : ℝ} (hacc : Accepted (neuronJet c w b T))
    (hT : JetOn T l r id) :
    JetOn (neuronJet c w b T) l r fun t =>
      value c.toBits * Real.tanh (value w.toBits * t + value b.toBits) := by
  unfold neuronJet at hacc ⊢
  obtain ⟨vA, vY, hon, -⟩ := (jetMul_sound _ _).2.2.1 hacc
  obtain ⟨vZ, honY, -⟩ := (jetTanh_sound _).2.2.1 (accepted_of_valid vY)
  obtain ⟨vM, vB, honZ, -⟩ := (jetAdd_sound _ _).2.2.1 (accepted_of_valid vZ)
  obtain ⟨vW, -, honM, -⟩ := (jetMul_sound _ _).2.2.1 (accepted_of_valid vM)
  have hM := honM l r _ _ (jetConst_on (accepted_of_valid vW) l r) hT
  have hZ := honZ l r _ _ hM (jetConst_on (accepted_of_valid vB) l r)
  have hY := honY l r _ hZ
  have hN := hon l r _ _ (jetConst_on (accepted_of_valid vA) l r) hY
  exact jetOn_congr hN fun t => by simp

/-- The network's partial sum over the first `k` neurons. -/
noncomputable def partialNet (c w b : Array Float) (d : Float) (k : ℕ) (t : ℝ) : ℝ :=
  value d.toBits + ∑ j ∈ Finset.range k, cf c j * Real.tanh (cf w j * t + cf b j)

theorem cf_of_lt {a : Array Float} {j : ℕ} (h : j < a.size) : cf a j = value a[j]!.toBits := by
  unfold cf; rw [ite_eq_left h]

/-- An accepted jet of the network encloses `net c w b d` on every cell on which `X` contains every
point. -/
theorem netJet_on {c w b : Array Float} {d : Float} {X : Interval} {l r : ℝ}
    (hc : c.size < 2 ^ 63) (hw : w.size = c.size) (hb : b.size = c.size)
    (hX : ∀ t ∈ Icc l r, Contains X t) (hacc : Accepted (netJet c w b d X)) :
    JetOn (netJet c w b d X) l r (net c w b d) := by
  have hT := idJet_on hX
  have key := loop_induction (n := c.size.toUInt64) (init := jetConst d)
    (f := fun j acc => jetAdd acc (neuronJet c[j.toNat]! w[j.toNat]! b[j.toNat]! (idJet X)))
    (fun k acc => Accepted acc → JetOn acc l r (partialNet c w b d k))
    (fun h => jetOn_congr (jetConst_on h l r) fun t => by simp [partialNet])
    (fun k s hk ih h => by
      rw [size_word hc] at hk
      obtain ⟨vs, vN, hon, -⟩ := (jetAdd_sound _ _).2.2.1 h
      have hN := neuron_on (accepted_of_valid vN) hT
      refine jetOn_congr (hon l r _ _ (ih (accepted_of_valid vs)) hN) fun t => ?_
      rw [idx (by omega)]
      simp only [Pi.add_apply, partialNet, Finset.sum_range_succ, cf_of_lt hk,
        cf_of_lt (show k < w.size by omega), cf_of_lt (show k < b.size by omega)]
      ring)
  rw [size_word hc] at key
  exact key hacc

/-! ### The cells and the ends -/

theorem neg_one_not : ¬(0.0 : Float) ≤ -1.0 := fun h => by
  have := (zero_le_iff neg_one_lit.1).mp h
  rw [neg_one_lit.2] at this
  norm_num at this

theorem jetAccepted_iff (J : Jet2) : jetAccepted J = true ↔ Accepted J := by
  unfold jetAccepted Accepted
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- A nonnegative `cellResidual` on an accepted interval `X` that contains every point of `[l, r]`
is finite and bounds `|-v'' - a|` at every point of `[l, r]`. -/
theorem cellResidual_sound {a c w b : Array Float} {d : Float} {X : Interval} {l r : ℝ}
    (ha : a.size < 2 ^ 64) (hc : c.size < 2 ^ 63) (hw : w.size = c.size) (hb : b.size = c.size)
    (hX : ∀ t ∈ Icc l r, Contains X t) (h : (0.0 : Float) ≤ cellResidual a c w b d X) :
    Finite (cellResidual a c w b d X).toBits ∧ 0 ≤ value (cellResidual a c w b d X).toBits ∧
      ∀ t ∈ Icc l r, |-deriv (deriv (net c w b d)) t - (poly a).eval t| ≤
        value (cellResidual a c w b d X).toBits := by
  unfold cellResidual at h ⊢
  dsimp only at h ⊢
  split at h
  next hv =>
    rw [ite_eq_left hv]
    obtain ⟨fs, s0, hs⟩ := slope_bound h
    have hon := netJet_on hc hw hb hX ((jetAccepted_iff _).mp hv)
    refine ⟨fs, s0, fun t ht => hs _ ?_⟩
    exact encloses_sub (encloses_neg fun _ => hon.deriv2_mem ht)
      (hornerI_encloses a X ha fun _ => hX t ht)
  next => exact absurd h neg_one_not

theorem contains_point {t : Float} (ht : Finite t.toBits) : Contains (point t) (value t.toBits) :=
  encloses_point t (by rw [point_eq_of ht])

/-- A nonnegative `endGap` at a finite `t` is finite and bounds `|v(t) - g|`. -/
theorem endGap_sound {c w b : Array Float} {d t g : Float} (hc : c.size < 2 ^ 63)
    (hw : w.size = c.size) (hb : b.size = c.size) (ht : Finite t.toBits)
    (h : (0.0 : Float) ≤ endGap c w b d t g) :
    Finite (endGap c w b d t g).toBits ∧ 0 ≤ value (endGap c w b d t g).toBits ∧
      |net c w b d (value t.toBits) - value g.toBits| ≤ value (endGap c w b d t g).toBits := by
  unfold endGap at h ⊢
  dsimp only at h ⊢
  split at h
  next hv =>
    rw [ite_eq_left hv]
    obtain ⟨fs, s0, hs⟩ := slope_bound h
    have hX : ∀ s ∈ Icc (value t.toBits) (value t.toBits), Contains (point t) s := by
      intro s hs'
      rw [le_antisymm hs'.2 hs'.1]
      exact contains_point ht
    obtain ⟨f₁, f₂, hf⟩ := netJet_on hc hw hb hX ((jetAccepted_iff _).mp hv)
    have cv := (hf _ ⟨le_rfl, le_rfl⟩).2.2.1
    exact ⟨fs, s0, hs _ (encloses_sub (fun _ => cv) (encloses_point g))⟩
  next => exact absurd h neg_one_not

/-! ### The input check -/

theorem netInputOk_iff {a c w b x : Array Float} {d L g₀ g₁ tol : Float} (ha : a.size < 2 ^ 63)
    (hc : c.size < 2 ^ 63) (hw : w.size < 2 ^ 63) (hb : b.size < 2 ^ 63) (hx : x.size < 2 ^ 63) :
    netInputOk a c w b d x L g₀ g₁ tol = true ↔ ValidNet a c w b x d L g₀ g₁ tol := by
  have sz : ∀ p q : Array Float, p.size < 2 ^ 63 → q.size < 2 ^ 63 →
      (p.size.toUInt64 = q.size.toUInt64 ↔ p.size = q.size) := by
    intro p q hp hq
    rw [← UInt64.toNat_inj, size_word hp, size_word hq]
  unfold netInputOk ValidNet Mesh
  simp only [Bool.and_eq_true, finite_iff, coeffsOk_iff ha, coeffsOk_iff hc, coeffsOk_iff hw,
    coeffsOk_iff hb, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fL, pL⟩, f0⟩, f1⟩, ft⟩, fd⟩, ca⟩, cc⟩, cw⟩, cb⟩, sw⟩, sb⟩, mx⟩
    exact ⟨fL, (positive_iff fL).mp pL, f0, f1, ft, fd, ca, cc, cw, cb, (sz w c hw hc).mp sw,
      (sz b c hb hc).mp sb, (meshOk_iff hx fL).mp mx⟩
  · rintro ⟨fL, pL, f0, f1, ft, fd, ca, cc, cw, cb, sw, sb, mx⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fL, (positive_iff fL).mpr pL⟩, f0⟩, f1⟩, ft⟩, fd⟩, ca⟩, cc⟩, cw⟩, cb⟩,
      (sz w c hw hc).mpr sw⟩, (sz b c hb hc).mpr sb⟩, (meshOk_iff hx fL).mpr mx⟩

/-! ### The checker -/

/-- The words of `residualBound` with its flag set: a finite nonnegative word that bounds
`|-v'' - a|` at every point of `[0, L]`. -/
theorem residualBound_sound {a c w b x : Array Float} {d L : Float} (ha : a.size < 2 ^ 64)
    (hc : c.size < 2 ^ 63) (hw : w.size = c.size) (hb : b.size = c.size) (hx : x.size < 2 ^ 63)
    (m : Mesh x L) (h : (residualBound a c w b d x).1 = true) :
    Finite (residualBound a c w b d x).2.toBits ∧ 0 ≤ value (residualBound a c w b d x).2.toBits ∧
      ∀ t ∈ Icc 0 (value L.toBits), |-deriv (deriv (net c w b d)) t - (poly a).eval t| ≤
        value (residualBound a c w b d x).2.toBits := by
  have h2 := m.1
  have hn : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, size_word hx]; simp; omega),
      size_word hx]; rfl
  have hcell : ∀ k, decide ((0.0 : Float) ≤ cellResidual a c w b d
      (make x[(k : UInt64).toNat]! x[(k + 1).toNat]!)) = true →
      Finite (cellResidual a c w b d (make x[(k : UInt64).toNat]! x[(k + 1).toNat]!)).toBits :=
    fun k hk => by
      have h0 := of_decide_eq_true hk
      unfold cellResidual at h0 ⊢
      dsimp only at h0 ⊢
      split at h0
      next hv => rw [ite_eq_left hv]; exact (slope_bound h0).1
      next => exact absurd h0 neg_one_not
  unfold residualBound at h ⊢
  obtain ⟨-, fe, ge, hk⟩ := maxLoop (ok := fun i => decide ((0.0 : Float) ≤
      cellResidual a c w b d (make x[i.toNat]! x[(i + 1).toNat]!)))
    (w := fun i => cellResidual a c w b d (make x[i.toNat]! x[(i + 1).toNat]!))
    hcell (fun _ => zero_lit_value.1) h
  rw [zero_lit_value.2] at ge
  refine ⟨fe, ge, fun t ht => ?_⟩
  obtain ⟨i, hi, t1, t2⟩ := mesh_cover m ht
  obtain ⟨ok, le⟩ := hk i (by rw [hn]; exact hi)
  rw [idx (by omega), idx1 (by omega)] at ok le
  have hX : ∀ s ∈ Icc (val x i) (val x (i + 1)), Contains (make x[i]! x[i + 1]!) s :=
    fun s hs => make_encloses hs.1 hs.2 (cell_bounded m (i := i) (by omega)).1
  exact ((cellResidual_sound ha hc hw hb hX (of_decide_eq_true ok)).2.2 t ⟨t1, t2⟩).trans le

end Library.Numerics.Poisson.Network
