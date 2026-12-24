module

public import Verified.Memory.LinePass
public import Verified.Examples.Lines.LinesProof
public import Demos.RandomChoice.Compiled

@[expose] public section

namespace Verified.Memory.Lines.Choice

open Demos.RandomChoice LeanExe.Pipeline LeanExe.Optimization

set_option maxRecDepth 16384

theorem savings (xs : Array UInt64) :
    Demos.RandomChoice.compiled.render.bound xs =
      Verified.Bytes.allocationCost (textSize xs).toNat + 8 * (textSize xs).toNat + 56 := by
  rw [Demos.RandomChoice.compiled.render.bound_eq, Verified.blockCost_eq]
  omega

/-- The other user of the byte writer consumes the caller's buffer.
Its generated bound must remain zero after the call is redirected. -/
def Picks (m : Wasm.Module) : Prop :=
  ({name := "putPicks", funcIdx := 12} : Wasm.Export) ∈ m.exports ∧
  ∃ bound : Moved LeanExe.Bytes × UInt64 × LeanExe.Bytes × UInt64 → Nat,
    (∀ x, bound x = 0) ∧
    ImplementsA false m 12
      (fun x : Moved LeanExe.Bytes × UInt64 × LeanExe.Bytes × UInt64 =>
        putPicksSpec (x.1.val, x.2.1, x.2.2.1, x.2.2.2))
      (fun x heap store => heap.Within store m (bound x))
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + bound x)

theorem picks : Picks compiled.module := by
  refine ⟨by decide +kernel, compiled.putPicks.bound, ?_, ?_⟩
  · intro x
    exact compiled.putPicks.bound_eq x.1.val x.2.1 x.2.2.1 x.2.2.2
  · apply Verified.implementsA_congr compiled.putPicks.trapFree
    rintro _ _ _ x ⟨_, _, _, _, _, _, _, _, _, _, _, hdraw, _⟩
    exact putPicks_eq x.1.val x.2.1 x.2.2.1 x.2.2.2 (Bytes.size_lt_of_borrowed hdraw)

def Shared (before after : Wasm.Module) : Prop :=
  Direct renderSpec textSize Demos.RandomChoice.compiled.render.bound before after ∧
  Picks before ∧ Picks after

theorem certificate : Shared Demos.RandomChoice.compiled.module compiled.module :=
  ⟨⟨(by decide +kernel), (by decide +kernel), Demos.RandomChoice.render_callSpec,
    (fun xs => by rw [savings]; omega), callSpec⟩,
    ⟨(by decide +kernel), Demos.RandomChoice.compiled.putPicks.bound,
      (fun x => putPicks_bound x.1.val x.2.1 x.2.2.1 x.2.2.2), putPicks_implements⟩, picks⟩

def pass := validate _ _ certificate (LineCode.candidate .choice)

end Verified.Memory.Lines.Choice
