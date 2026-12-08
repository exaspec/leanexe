module

public import Library.Numerics.Integration.Adaptive.Compiled
public import Library.Numerics.Integration.Adaptive.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the adaptive cover: the export `integrateAdaptive` of the compiled module
returns without a trap and without allocating a result that meets `AdaptiveSpec`.
-/

namespace Library.Numerics.Integration.Adaptive

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open CodeLib.IEEE64 (value Finite)

theorem integrateAdaptive_export :
    ({ name := "integrateAdaptive", funcIdx := 34 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The relation of `integrateAdaptive_master` between the input and the result `res`, for the
polynomial `p(x) = Σₖ c[k] xᵏ`.  The status is 0, 1, 2, or 3, and 3 exactly when the input is not
`ValidAdaptive` (finite `a ≤ b`, a finite tolerance `tol ≥ 0`, at most `2^12` finite coefficients,
and a budget of at most `2^20` steps).  A result with status 0 or 2 comes from valid input and has
finite ordered ends that enclose `∫ₐᵇ p`, with no premise on the integrand, whatever cells the
march chose; status 0 adds that the width is at most `tol`. -/
def AdaptiveSpec (c : Array Float) (a b tol : Float) (fuel : UInt64) (res : Interval) : Prop :=
  let I := ∫ s in (value a.toBits)..(value b.toBits), (poly c).eval s
  (res.status = 0 ∨ res.status = 1 ∨ res.status = 2 ∨ res.status = 3) ∧
  (res.status = 3 ↔ ¬ValidAdaptive c a b tol fuel) ∧
  (res.status = 0 ∨ res.status = 2 → ValidAdaptive c a b tol fuel ∧ Finite res.lo.toBits ∧
    Finite res.hi.toBits ∧ value res.lo.toBits ≤ I ∧ I ≤ value res.hi.toBits) ∧
  (res.status = 0 → value res.hi.toBits - value res.lo.toBits ≤ value tol.toBits)

theorem integrateAdaptive_spec (c : Array Float) (a b tol : Float) (fuel : UInt64)
    (hc : c.size < 2 ^ 29) :
    AdaptiveSpec c a b tol fuel (integrateAdaptive c a b tol fuel) := by
  have hc' : c.size < 2 ^ 64 := hc.trans (by norm_num)
  obtain ⟨hs, h3⟩ := integrateAdaptive_status (a := a) (b := b) (tol := tol) (fuel := fuel) hc'
  exact ⟨hs, h3, fun h => integrateAdaptive_sound hc' h,
    fun h => integrateAdaptive_success hc' h⟩

/-- **An adaptive validated cover.**  The export `integrateAdaptive`, called from a ready store on
any array `c`, words `a`, `b`, `tol`, and budget `fuel`, returns without a trap and without
allocating an interval that satisfies `AdaptiveSpec`. -/
theorem integrateAdaptive_master :
    Verified.Master compiled.module compiled.tables "integrateAdaptive" (fun _ => 0)
      (fun _ : Array Float × Float × Float × Float × UInt64 => True)
      (fun x (res : Interval) => AdaptiveSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 res) :=
  .of_trapFree (.ofA compiled.integrateAdaptive.trapFree) nofun integrateAdaptive_export
    (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by
      obtain ⟨c, a, b, tol, fuel⟩ := x
      rwa [compiled.integrateAdaptive.bound_eq] at h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, _⟩ _ =>
      integrateAdaptive_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (by simpa using h1.values.size_lt_memory32)

#print axioms integrateAdaptive_master
#print axioms integrateAdaptive_sound
#print axioms integrateAdaptive_success
#print axioms integrateAdaptive_status
#print axioms march_covers
#print axioms accept_covers
#print axioms keep_covers
#print axioms simpsonCell_sound

end Library.Numerics.Integration.Adaptive
