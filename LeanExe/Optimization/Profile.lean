module

public import LeanExe.Optimization.Advanced
public import LeanExe.Optimization.IntegerLoops
public import LeanExe.Optimization.IntegerCalls

@[expose] public section

/-! Standard, interface-preserving profiles for the verified corpus.
Keep a concrete recipe for each alternative so file proofs can replay
just the selected rewrite, independently of the driver and its report. -/

namespace LeanExe.Optimization

open Wasm

/-- Keep the original loop shape in the normal release profile. -/
def reuseEdit (m : Module) : Context.Rewrite m :=
  Context.chain (rangeEdit m) <| Context.chain (Reuse.edit m) (Reuse.coalescing m)

/-- Both contextual edits inspect the same normalized callee definitions. -/
def aggressiveWith {m : Module} (arrays : Context.Rewrite m) :=
  Context.chain (aliasWith arrays) (Specialize.edit m)

def aggressiveEdit (m : Module) := aggressiveWith (ArrayRange.edit m)

def runtimeEdit (m : Module) :=
  Context.chain (aggressiveWith (IntegerLoops.edit m)) (IntegerCalls.edit m)

inductive Recipe where
  | original | compact | localRules | bounds | loops
  | ranges | reuse | alias | specialized | aggressive | runtime
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Recipe

def label : Recipe → String
  | .original => "original"
  | .compact => "compact"
  | .localRules => "localRules"
  | .bounds => "bounds"
  | .loops => "loops"
  | .ranges => "ranges"
  | .reuse => "reuse"
  | .alias => "alias"
  | .specialized => "specialized"
  | .aggressive => "aggressive"
  | .runtime => "runtime"

def output (r : Recipe) (m : Module) : Module :=
  match r with
  | .original => m
  | .compact => rewriteBodies Optimization.compact m
  | .localRules => rewriteBodies simplify m
  | .bounds => rewriteBodies checkedBounds m
  | .loops => rewriteBodies prepare m
  | .ranges => transformed rangeEdit m
  | .reuse => transformed reuseEdit m
  | .alias => transformed aliasEdit m
  | .specialized => transformed allEdits m
  | .aggressive => transformed aggressiveEdit m
  | .runtime => transformed runtimeEdit m

def Forms (m : Module) := ∀ f ∈ m.funcs, Encoding.checkProgramForm f.body = true

instance (m : Module) : Decidable (Forms m) := by unfold Forms; infer_instance

theorem correct (r : Recipe) (m : Module) (before : Forms m) (after : Forms (r.output m)) :
    Equivalent m (r.output m) := by
  have localEdit (edit : Rewrite) := Rewrite.correct edit m fun f hf =>
    Encoding.checkProgramForm_sound (before f hf)
  cases r with
  | original => exact Equivalent.refl m
  | compact => exact localEdit Optimization.compact
  | localRules => exact localEdit simplify
  | bounds => exact localEdit checkedBounds
  | loops => exact localEdit prepare
  | ranges => exact transformed_correct rangeEdit m before after
  | reuse => exact transformed_correct reuseEdit m before after
  | alias => exact transformed_correct aliasEdit m before after
  | specialized => exact transformed_correct allEdits m before after
  | aggressive => exact transformed_correct aggressiveEdit m before after
  | runtime => exact transformed_correct runtimeEdit m before after

def pass (r : Recipe) : Pass Equivalent where
  apply m := do
    if h : Forms m then
      let out := r.output m
      if k : Forms out then return ⟨out, r.correct m h k⟩
      else throw "unsupported optimized instruction or block type"
    else throw "unsupported input instruction or block type"

end Recipe

inductive Level where
  | O0 | O1 | O2 | O3 | Os | runtime
  deriving Repr, BEq, DecidableEq

namespace Level

def parse : String → Option Level
  | "-O0" => some .O0
  | "-O1" => some .O1
  | "-O2" => some .O2
  | "-O3" => some .O3
  | "-Os" => some .Os
  | "-Oruntime" => some .runtime
  | _ => none

def alternatives : List Recipe :=
  [.aggressive, .specialized, .alias, .reuse, .ranges, .loops, .bounds, .localRules, .compact]

def sizeCost : Cost := fun m => (Encoding.encode m).map ByteArray.size

def bySize := leastCost sizeCost (alternatives.map Recipe.pass)

def fixed : Level → Option Recipe
  | .O0 => some .original
  | .O1 => some .localRules
  | .O2 => some .reuse
  | .O3 => some .aggressive
  | .Os => none
  | .runtime => some .runtime

def pass (level : Level) : Pass Equivalent :=
  match level.fixed with
  | some r => r.pass
  | none => { apply := fun m => do
      let out ← bySize.apply m
      return ⟨out.val, out.property.1⟩ }

theorem sizeMinimum {m n : Module} (h : Level.Os.pass.run m = .ok n) :
    Minimum sizeCost (alternatives.map Recipe.pass) m n := by
  apply bySize.sound
  change (bySize.run m) = .ok n
  simp only [pass, fixed, Pass.run, bind, Except.bind] at h ⊢
  cases e : bySize.apply m <;> simp [e, Except.map, pure, Except.pure] at h ⊢ <;> assumption

theorem sound (level : Level) {m n : Module} (h : level.pass.run m = .ok n) :
    Equivalent m n := level.pass.sound h

theorem fileSound (level : Level) {a b : ByteArray} (h : level.pass.runFile a = .ok b) :
    Encoded Equivalent a b := level.pass.file_sound h

end Level
end LeanExe.Optimization
