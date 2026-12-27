import Demos.Gpt32.Verified
import Library.Random.Lcg.Verified
import Library.Random.Xorshift.Verified
import Library.Sorting.Insertion.Compiled

namespace Performance

theorem advance_bounds (n seed : UInt64) :
    Library.Random.Lcg.compiled.advance.bound (n, seed) = 0 ∧
    Library.Random.Xorshift.compiled.advance.bound (n, seed) = 0 :=
  ⟨Library.Random.Lcg.compiled.advance.bound_eq n seed,
   Library.Random.Xorshift.compiled.advance.bound_eq n seed⟩

open Demos.Gpt32.Verified

theorem layerNorm32_bound (x g b : Array Float32) (d : UInt64) (nf : Float32) :
    compiled.layerNorm32.bound (x, g, b, d, nf) = 8 * d.toNat + 56 := by
  rw [compiled.layerNorm32.bound_eq, Verified.blockCost_eq]

theorem linear32_bound (x w b : Array Float32) (k m : UInt64) :
    compiled.linear32.bound (x, w, b, k, m) = 8 * m.toNat + 56 := by
  rw [compiled.linear32.bound_eq, Verified.blockCost_eq]

open Verified in
theorem sortInsert_bound (xs : Array UInt64) :
    Library.Sorting.Insertion.compiled.sortInsert.bound xs ≤ 72 + 80 * xs.size := by
  rw [Library.Sorting.Insertion.compiled.sortInsert.bound_eq, loopCost_const]
  simp only [LeanExe.build, Array.size_ofFn, blockCost_eq, creditCost, paidGrowCost_eq,
    UInt64.toNat_zero, Nat.toUInt64, UInt64.toNat_ofNat']
  have := Nat.mod_le xs.size (2 ^ 64)
  omega

#print axioms advance_bounds
#print axioms sortInsert_bound
#print axioms linear32_bound
#print axioms layerNorm32_bound

end Performance
