module

public import Verified.Examples.Lines.Histogram
public import Verified.Examples.Lines.Choice
public import Verified.Memory.Transfer

@[expose] public section

/-! Apply allocation elimination before local simplification. Keep the
original two-module contract, including the second user of the writer. -/

namespace Verified.Memory.Lines

open Wasm LeanExe.Optimization

variable {src mid dst : Module}

private theorem exports (eq : Equivalent mid dst) : dst.exports = mid.exports := by
  have h := congrArg Module.exports eq.metadata
  exact h

theorem Direct.transfer {spec size bound} (h : Direct spec size bound src mid)
    (eq : Equivalent mid dst) : Direct spec size bound src dst := by
  obtain ⟨before, after, source, savings, target⟩ := h
  exact ⟨before, by rw [exports eq]; exact after, source, savings, eq.callSpec target⟩

theorem Choice.Shared.transfer (h : Choice.Shared src mid) (eq : Equivalent mid dst) :
    Choice.Shared src dst := by
  obtain ⟨render, old, name, bound, zero, picks⟩ := h
  refine ⟨render.transfer eq, old, ?_, bound, zero, ?_⟩
  · rw [exports eq]
    exact name
  · simp only [← eq.within]
    exact eq.heapEntry picks

def Histogram.optimized : Pass (Direct Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound) :=
  Histogram.pass.compose peepholes Direct.transfer

def Choice.optimized : Pass Choice.Shared :=
  Choice.pass.compose peepholes Choice.Shared.transfer

end Verified.Memory.Lines
