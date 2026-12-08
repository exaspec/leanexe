module

public import Demos.Conjunction.Soundness
public import Library.Numerics.Integration.Spec

@[expose] public section

/-!
The Conjunction demo's sum of panels through the panel lemmas of the integration library.  The
demo proves its enclosure of the integral with `Demos.Conjunction.panel_of_core` and
`Demos.Conjunction.panels_of_panel`, which state the panel and the loop for its own integrand
`Model.core`.  `panels_contains` derives the same enclosure from the library's general forms,
`Library.Numerics.Integration.panel_contains` and `Library.Numerics.Integration.loop_panels_contains`,
and the demo's enclosure of its integrand, `Demos.Conjunction.panelCore_sound`, without the demo's
two lemmas.
-/

namespace Demos.Conjunction.LibraryPanels

open Library.Numerics.Interval Library.Numerics.Float64 Demos.Conjunction
open Library.Numerics.Integration (panel_contains loop_panels_contains)
open CodeLib.IEEE64 (value Finite)

/-- One panel of the demo, `panel tab st a b`, contains the integral of `Model.core` over
`[a, b]` when `a` and `b` lie in `[-r, r]`: the library's `panel_contains` with the width
`sub (point b) (point a)` and the core `panelCore tab st (make a b)`. -/
theorem panel_contains_core {st : Setup} {r : Float} {m1 m2 c11 c12 c22 : ℝ}
    (S : SetupSound st r m1 m2 c11 c12 c22) (hc : 0 < c11) {a b : Float}
    (hab : Finite r.toBits →
      -value r.toBits ≤ value a.toBits ∧ value b.toBits ≤ value r.toBits)
    (h : (panel Exp.expTable st a b).status = 0) :
    Contains (panel Exp.expTable st a b)
      (∫ x in (value a.toBits)..(value b.toBits),
        Model.core m1 m2 c11 c12 c22 (value r.toBits) x) := by
  obtain ⟨-, s2, -⟩ := mul_sound h
  obtain ⟨sX, fr, -⟩ := panelCore_sound S hc s2
  obtain ⟨-, -, hle, hmk⟩ := make_sound sX
  obtain ⟨ha, hb⟩ := hab fr
  refine panel_contains hle
    ((Model.continuous_core _ _ _ _ _ _).intervalIntegrable _ _) (fun hW => ?_) (fun hC => ?_) h
  · obtain ⟨s3, s4, hs⟩ := sub_sound hW
    exact hs _ _ (point_sound s3).2 (point_sound s4).2
  · obtain ⟨-, -, hp⟩ := panelCore_sound S hc hC
    exact fun x hx => (hp x (hmk x hx.1 hx.2)
      (sq_le_sq' (ha.trans hx.1) (hx.2.trans hb))).2

/-- **The demo's sum of panels through the library.**  The accepted sum of the demo's panels over
the partition points of `[-r, r]` contains the integral of `Model.core` over `[-r, r]`: the
library's `loop_panels_contains` with `panel_contains_core` for each panel. -/
theorem panels_contains {st : Setup} {r : Float} {n : UInt64} {m1 m2 c11 c12 c22 : ℝ}
    (S : SetupSound st r m1 m2 c11 c12 c22) (hc : 0 < c11) (fr : Finite r.toBits)
    (hr : 0 < value r.toBits) (hn : 1 ≤ n) (h : (panels Exp.expTable st r n).status = 0) :
    Contains (panels Exp.expTable st r n)
      (∫ x in (-value r.toBits)..(value r.toBits),
        Model.core m1 m2 c11 c12 c22 (value r.toBits) x) := by
  unfold panels at h ⊢
  have key := loop_panels_contains (n := n)
    (f := Model.core m1 m2 c11 c12 c22 (value r.toBits))
    (x := fun k => value (node r n (UInt64.ofNat k)).toBits)
    (P := fun i => panel Exp.expTable st (node r n i) (node r n (i + 1)))
    (fun _ _ => (Model.continuous_core _ _ _ _ _ _).intervalIntegrable _ _)
    (fun k _ hs => by
      have e : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
        rw [UInt64.ofNat_add]
        rfl
      have hs' : (panel Exp.expTable st (node r n (UInt64.ofNat k))
          (node r n (UInt64.ofNat k + 1))).status = 0 := hs
      have hP := panel_contains_core S hc (fun fr' =>
        ⟨(node_bounds r n _ fr' hr.le).2.1, (node_bounds r n _ fr' hr.le).2.2⟩) hs'
      rw [e] at hP
      show Contains (panel Exp.expTable st (node r n (UInt64.ofNat k))
        (node r n (UInt64.ofNat k + 1))) _
      rw [e]
      exact hP) h
  have hl : node r n (UInt64.ofNat n.toNat) = r := by
    rw [UInt64.ofNat_toNat]
    exact node_last r n hn
  have hz : node r n (UInt64.ofNat 0) = -r := node_zero r n
  rwa [hl, hz, (neg_value fr).2] at key

#print axioms panels_contains

end Demos.Conjunction.LibraryPanels
