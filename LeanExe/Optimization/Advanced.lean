module

public import LeanExe.Optimization.Hoist
public import LeanExe.Optimization.Specialize
public import LeanExe.Optimization.Peephole
public import LeanExe.Optimization.RangeFold
public import LeanExe.Optimization.Version
public import LeanExe.Optimization.Reuse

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

/-- Both contextual rules consult the same normalized module. Compose
their body proofs before lifting once across the module call graph. -/
def Context.chain {m : Module} (first second : Context.Rewrite m) : Context.Rewrite m :=
  fun p =>
    let a := first p
    let b := second a.val
    ⟨b.val, fun f _ st s env => (a.property f st s env).trans (b.property f st s env)⟩

def foldIntervals (m : Module) : Context.Rewrite m := fun p =>
  let out := Interval.fold p
  ⟨out.val, fun f => out.property f m⟩

def rangeWith {m : Module} (arrays : Context.Rewrite m) := Context.chain arrays (foldIntervals m)

def rangeEdit (m : Module) := rangeWith (ArrayRange.edit m)

/-- Forward equal reads, then specialize separated loops and simplify
the new constant branch in the fast arm. -/
def aliasWith {m : Module} (arrays : Context.Rewrite m) : Context.Rewrite m :=
  Context.chain (rangeWith arrays) <| Context.chain (Reuse.edit m) <|
    Context.chain (Reuse.coalescing m) <| Context.chain (Alias.edit m) (foldIntervals m)

def aliasEdit (m : Module) := aliasWith (ArrayRange.edit m)

def allEdits (m : Module) := Context.chain (rangeEdit m) (Specialize.edit m)

def afterLoops (edit : (m : Module) → Context.Rewrite m) : Pass Equivalent :=
  (bodyPass prepare).compose (Context.pass edit) Equivalent.trans

def ranges := afterLoops rangeEdit
def aliases := afterLoops aliasEdit
def advanced := afterLoops allEdits

/-- Specialization trades code size for fewer calls. Let the consumer
measure each cumulative stage and the unchanged original. -/
def chooseStage (cost : Cost) :=
  leastCost cost [advanced, aliases, ranges, bodyPass prepare, bodyPass checkedBounds, peepholes, bodyPass compact]

def smallest := chooseStage (fun m => (Encoding.encode m).map ByteArray.size)

theorem ranges_sound {m n : Module} (ok : ranges.run m = .ok n) : Equivalent m n :=
  ranges.sound ok

theorem ranges_file {input output : ByteArray} (ok : ranges.runFile input = .ok output) :
    Encoded Equivalent input output := ranges.file_sound ok

theorem aliases_sound {m n : Module} (ok : aliases.run m = .ok n) : Equivalent m n :=
  aliases.sound ok

theorem aliases_file {input output : ByteArray} (ok : aliases.runFile input = .ok output) :
    Encoded Equivalent input output := aliases.file_sound ok

theorem advanced_sound {m n : Module} (ok : advanced.run m = .ok n) : Equivalent m n :=
  advanced.sound ok

theorem advanced_file {input output : ByteArray} (ok : advanced.runFile input = .ok output) :
    Encoded Equivalent input output := advanced.file_sound ok

/-- A concrete witness for kernel checks on the actual output bytes. -/
def transformed (edit : (m : Module) → Context.Rewrite m) (src : Module) :=
  Context.result (edit (rewriteBodies prepare src))

def optimized := transformed allEdits

theorem transformed_correct (edit : (m : Module) → Context.Rewrite m) (src : Module)
    (forms : ∀ f ∈ src.funcs, Encoding.checkProgramForm f.body = true)
    (finalForms : ∀ f ∈ (transformed edit src).funcs, Encoding.checkProgramForm f.body = true) :
    Equivalent src (transformed edit src) :=
  (Rewrite.correct prepare src (fun f hf => Encoding.checkProgramForm_sound (forms f hf))).trans
    (Context.correct _ finalForms)

theorem optimized_correct (src : Module)
    (forms : ∀ f ∈ src.funcs, Encoding.checkProgramForm f.body = true)
    (finalForms : ∀ f ∈ (optimized src).funcs, Encoding.checkProgramForm f.body = true) :
    Equivalent src (optimized src) := transformed_correct allEdits src forms finalForms

end LeanExe.Optimization
