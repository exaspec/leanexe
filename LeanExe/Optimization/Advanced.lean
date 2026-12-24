module

public import LeanExe.Optimization.Hoist
public import LeanExe.Optimization.Specialize
public import LeanExe.Optimization.Peephole

@[expose] public section

namespace LeanExe.Optimization

open Wasm

theorem Equivalent.trans {a b c : Module} (ab : Equivalent a b) (bc : Equivalent b c) :
    Equivalent a c := by
  refine ⟨?_, bc.frames.trans ab.frames, ?_⟩
  · exact (congrArg (fun m : Module => { m with funcs := a.funcs }) bc.metadata).trans ab.metadata
  · intro σ f id st args env
    rcases ab.runs f id st args env with eq | ⟨x,y,ex,ey⟩
    · rw [eq]; exact bc.runs f id st args env
    rcases bc.runs f id st args env with eq | ⟨_,z,_,ez⟩
    · exact .inr ⟨x,y,ex,eq.symm.trans ey⟩
    · exact .inr ⟨x,z,ex,ez⟩

/-- Start with the normal local rules. Range proofs use their normalized
guards. Direct calls specialize against the resulting arithmetic helpers. -/
def checkedBounds :=
  Rewrite.thenDo simplify (Rewrite.thenDo Bounds.eliminate (walk Shorten.locals))

def prepare := Rewrite.thenDo checkedBounds Motion.liftInvariants

def advanced : Pass Equivalent :=
  (bodyPass prepare).compose Specialize.calls Equivalent.trans

/-- Specialization trades code size for fewer calls. Let the consumer
measure each cumulative stage and the unchanged original. -/
def chooseStage (cost : Cost) :=
  leastCost cost [advanced, bodyPass prepare, bodyPass checkedBounds, peepholes, bodyPass compact]

def smallest := chooseStage (fun m => (Encoding.encode m).map ByteArray.size)

theorem advanced_sound {m n : Module} (ok : advanced.run m = .ok n) : Equivalent m n :=
  advanced.sound ok

theorem advanced_file {input output : ByteArray} (ok : advanced.runFile input = .ok output) :
    Encoded Equivalent input output := advanced.file_sound ok

/-- A concrete witness for kernel checks on the actual output bytes. -/
def optimized (src : Module) := Context.result (Specialize.edit (rewriteBodies prepare src))

theorem optimized_correct (src : Module)
    (forms : ∀ f ∈ src.funcs, Encoding.checkProgramForm f.body = true)
    (finalForms : ∀ f ∈ (optimized src).funcs, Encoding.checkProgramForm f.body = true) :
    Equivalent src (optimized src) :=
  (Rewrite.correct prepare src (fun f hf => Encoding.checkProgramForm_sound (forms f hf))).trans
    (Context.correct _ finalForms)

end LeanExe.Optimization
