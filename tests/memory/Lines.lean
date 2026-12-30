module

public import Verified.Examples.Lines.Histogram
public import Verified.Examples.Lines.Choice
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Check the actual inputs and outputs of the standalone rewrite.
Neither execution tests nor a checked template alone suffice. -/

open Verified.Memory.Lines LeanExe.Pipeline

namespace RenderFiles

set_option maxRecDepth 100000

/- A cost bound does not count calls. Inspect the direct call sites in
the decoded output separately. Each pair records the callee and how many
loops enclose the site. The LeanExe encoder's instruction domain has only
ordinary direct calls and these three nested control forms. -/
mutual
  def instructionSites (depth : Nat) : Wasm.Instruction → List (Nat × Nat)
    | .call i => [(i, depth)]
    | .block _ _ body _ _ => sites depth body
    | .loop _ _ body _ _ => sites (depth + 1) body
    | .iff _ _ yes no _ _ => sites depth yes ++ sites depth no
    | _ => []

  def sites (depth : Nat) : Wasm.Program → List (Nat × Nat)
    | [] => []
    | head :: tail => instructionSites depth head ++ sites depth tail
end

def calls (m : Wasm.Module) (i : Nat) :=
  m.funcs[i]?.map fun f => sites 0 f.body

def runtime (m : Wasm.Module) : Prop :=
  m.imports.length = 0 ∧
  ({name := "alloc", funcIdx := 0} : Wasm.Export) ∈ m.exports ∧
  ({name := "release", funcIdx := 1} : Wasm.Export) ∈ m.exports

def counts := binary_file% "../../build/mem-lines/histogram-source.wasm"
def countsOut := binary_file% "../../build/mem-lines/histogram.wasm"

theorem histogram_output : Wasm.Encoding.decode countsOut = .ok Histogram.compiled.module := by
  obtain ⟨bytes, locals⟩ := Histogram.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem histogram :
    Files Demos.RandomHistogram.renderSpec Histogram.length
      Demos.RandomHistogram.compiled.render.bound counts countsOut := by
  refine ⟨_, _, ?_, histogram_output, Histogram.certificate⟩
  obtain ⟨bytes, locals⟩ := Demos.RandomHistogram.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem histogram_sites :
    ∃ m, Wasm.Encoding.decode countsOut = .ok m ∧ runtime m ∧
      calls m 9 = some [(6, 1), (0, 0), (8, 1), (6, 1)] ∧
      calls m 8 = some [(6, 0), (7, 1)] ∧
      calls m 6 = some [] ∧ calls m 7 = some [] := by
  refine ⟨_, histogram_output, ?_⟩
  unfold runtime
  decide +kernel

def picks := binary_file% "../../build/mem-lines/choice-source.wasm"
def picksOut := binary_file% "../../build/mem-lines/choice.wasm"

theorem choice_output : Wasm.Encoding.decode picksOut = .ok Choice.compiled.module := by
  obtain ⟨bytes, locals⟩ := Choice.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem choice : LeanExe.Optimization.Encoded Choice.Shared picks picksOut := by
  refine ⟨_, _, ?_, choice_output, Choice.certificate⟩
  obtain ⟨bytes, locals⟩ := Demos.RandomChoice.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem choice_sites :
    ∃ m, Wasm.Encoding.decode picksOut = .ok m ∧ runtime m ∧
      calls m 9 = some [(7, 0), (0, 0), (8, 1), (5, 1)] ∧
      calls m 8 = some [(5, 0), (6, 1)] ∧ calls m 7 = some [(5, 1)] ∧
      calls m 5 = some [] ∧ calls m 6 = some [] ∧
      calls m 12 = some [(10, 1), (4, 1), (8, 1), (5, 1)] ∧
      calls m 10 = some [] ∧ calls m 4 = some [] := by
  refine ⟨_, choice_output, ?_⟩
  unfold runtime
  decide +kernel

#print axioms histogram
#print axioms choice
#print axioms histogram_sites
#print axioms choice_sites
#print axioms Verified.Memory.Lines.writeLine_eq
#print axioms Histogram.compiled.putLineBytes.bound_eq
#print axioms Choice.compiled.putLineBytes.bound_eq
#print axioms Histogram.callSpec
#print axioms Choice.callSpec
#print axioms Histogram.render_bound
#print axioms Histogram.savings
#print axioms Choice.savings
#print axioms Choice.picks
#print axioms LeanExe.Optimization.Pass.sound

end RenderFiles
