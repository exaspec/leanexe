module

public import Verified.Memory.LinePass
public import Verified.Examples.Lines.LinesProof
public import Demos.RandomHistogram.Compiled

@[expose] public section

namespace Verified.Memory.Lines.Histogram

open Demos.RandomHistogram

set_option maxRecDepth 16384

theorem savings (xs : Array UInt64) :
    Verified.Bytes.allocationCost (length xs).toNat + 72 ≤
      Demos.RandomHistogram.compiled.render.bound xs := by
  have h := render_text_size xs
  rw [Demos.RandomHistogram.compiled.render.bound_eq, Verified.blockCost_eq,
    length_eq, LeanExe.Dialect.size_toUInt64 _ (by omega)]
  simp only [Verified.creditCost, Array.size_empty, UInt64.reduceToNat]
  omega

theorem render_bound (xs : Array UInt64) :
    Verified.Bytes.allocationCost (length xs).toNat ≤ 264 := by
  rw [length_eq]
  exact (Verified.allocationCost_mono (render_text_size xs)).trans (by decide)

theorem certificate : Direct renderSpec length Demos.RandomHistogram.compiled.render.bound
    Demos.RandomHistogram.compiled.module compiled.module :=
  ⟨(by decide +kernel), (by decide +kernel),
    Demos.RandomHistogram.render_callSpec, (fun xs => by have := savings xs; omega), callSpec⟩

def pass := linePass .histogram _ _ certificate

end Verified.Memory.Lines.Histogram
