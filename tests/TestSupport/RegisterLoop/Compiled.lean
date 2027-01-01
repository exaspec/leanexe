module

public import TestSupport.RegisterLoop.Source
public import Verified.Reflect.Command

@[expose] public section

namespace RegisterLoop

verified_compile compiled := [repeatAffine]

theorem exported :
    (⟨"repeatAffine", 2⟩ : Wasm.Export) ∈ compiled.module.exports := by decide +kernel

theorem call (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit) (x n a c : UInt64) :
    Wasm.Runs false env compiled.module 2 store [.i64 c, .i64 a, .i64 n, .i64 x]
      fun t vs => t = store ∧ vs = [.i64 (repeatAffine x n a c)] :=
  (compiled.repeatAffine.pure env store (x,n,a,c)).mono fun _ vs ⟨same, result⟩ => by
    refine ⟨same, ?_⟩
    rw [← List.reverse_reverse vs, result]
    rfl

#print axioms call

end RegisterLoop
