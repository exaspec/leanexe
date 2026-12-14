module

public import Library.Numerics.Float64.Bessel.ScaledCompiled
public import Library.Numerics.Float64.Bessel.ScaledGuarantee
public import Verified.Master

@[expose] public section

namespace Library.Numerics.Float64.Bessel

theorem ynScaled_export :
    ({ name := "ynScaled", funcIdx := 34 } : Wasm.Export) ∈ scaledCompiled.module.exports := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Wasm call returns the Lean result, so the closed boundary checks apply to it.
For any input the only allowed change to the original recurrence is a same-sign
replacement in the largest finite binade. This statement does not bound the
distance of a replacement from the real Bessel function. -/
theorem ynScaled_master :
    Verified.Master scaledCompiled.module scaledCompiled.tables "ynScaled"
      scaledCompiled.ynScaled.bound (fun _ => True)
      (fun (p : UInt64 × Float) (r : Float) =>
        r = ynScaled p.1 p.2 ∧
        (r = yn p.1 p.2 ∨ Recovered (yn p.1 p.2).toBits r.toBits)) :=
  .of_trapFree scaledCompiled.ynScaled.trapFree
    (Verified.tables_at [0, 1, 2, 3, 4, 5] (by decide) rfl)
    ynScaled_export (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ p _ _ => ⟨rfl, ynScaled_recovery p.1 p.2⟩

#print axioms ynScaled_export
#print axioms ynScaled_master

end Library.Numerics.Float64.Bessel
