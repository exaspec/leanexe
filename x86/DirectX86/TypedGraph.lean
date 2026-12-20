module

public import DirectX86.TypedNested
public import DirectX86.ControlGraph

/-! Check each function once, and propagate success from callees to
callers. No edge can assume the result of its own round. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

theorem providesWord (lookup : m.funcs[i]? = some fn)
    (verified : im.verifyCall m i fn = true)
    (call : ImageCall m im.code im.entries e pos i fn)
    (psWord : fn.params = List.replicate fn.numParams .i64) (res : fn.results = [.i64]) :
    Provides m im e pos i fn := by
  intro target t dest results ws ps ts rest slot
  rw [results] at res
  cases res
  have usable : Usable m im e pos i fn := by rw [Usable, ite_eq_left verified]; exact call
  obtain ⟨_, _, _, _, _, _, all⟩ := call
  obtain ⟨y, ⟨f, done⟩, ⟨d, step⟩, _⟩ := all (fromSlot ws slot)
  have word : Yields m (m.imports.length+i) fn.numParams (fromSlot ws slot) y :=
    ⟨Unit, {}, m.initialStore, 0+f+1, trivial, done 0 _ _⟩
  refine ⟨.i64 y, d, .i64 y, usable.window lookup dest word, ?_⟩
  intro α fuel st host q
  rw [state, state, psWord, wordArgs, params_keep (Nat.le_add_right _ _)]
  exact step fuel st host _ _ rest q

def node (m : Module) (im : Native.Image) (i : Nat) (fn : Function) : Option Program :=
  if im.verifyCall m i fn then
    if fn.params = List.replicate fn.numParams .i64 ∧ fn.results = [.i64] then some [] else none
  else if (recover m im i fn).isSome then some (fn.body ++ sites fn) else none

def nodes (m : Module) (im : Native.Image) :=
  m.funcs.zipIdx.map fun (fn, i) => node m im i fn

def rounds (m : Module) (table : List (Option Program)) : Nat → List Bool
  | 0 => []
  | d+1 =>
    let prev := rounds m table d
    table.map fun p => p.any (dependencies m prev)

def linkedCalls (m : Module) (im : Native.Image) (i : Nat) (fn : Function) : Bool :=
  (recover m im i fn).isSome &&
    dependencies m (rounds m (nodes m im) m.funcs.length) (fn.body ++ sites fn)

theorem children_of {prev : List Bool} {p : Program}
    (sound : ∀ j f, m.funcs[j]? = some f → prev[j]? = some true → Provides m im e pos j f)
    (ok : dependencies m prev p = true) : Children m im e pos p := by
  intro j f mem lookup
  have valid := List.all_eq_true.mp ok (.call (m.imports.length+j)) mem
  change prev[m.imports.length+j-m.imports.length]?.getD false = true at valid
  rw [Nat.add_sub_cancel_left] at valid
  apply sound j f lookup
  cases eq : prev[j]? with
  | none => rw [eq] at valid; contradiction
  | some b => rw [eq] at valid; exact congrArg some valid

theorem rounds_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size) (d : Nat) :
    ∀ j f, m.funcs[j]? = some f → (rounds m (nodes m im) d)[j]? = some true →
      Provides m im e pos j f := by
  induction d with
  | zero => intro j f h ok; simp [rounds] at ok
  | succ d ih =>
    intro j f lookup yes
    rw [rounds, List.getElem?_map, nodes, List.getElem?_map, List.getElem?_zipIdx, lookup] at yes
    simp only [Option.map_some, Nat.zero_add, Option.some.injEq, node] at yes
    split at yes
    · rename_i total
      split at yes
      · rename_i sig
        exact providesWord lookup total (Native.Image.call image same lookup total) sig.1 sig.2
      · contradiction
    · rename_i no
      split at yes
      · rename_i h
        exact ((Option.get _ h).nested image same lookup (children_of ih yes)).provides no
      · contradiction

theorem linkedCalls_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (ok : linkedCalls m im i fn = true) :
    Nested m im e pos i fn := by
  obtain ⟨found, valid⟩ := Bool.and_eq_true_iff.mp ok
  exact (Option.get _ found).nested image same lookup (children_of (rounds_ok image same _) valid)

#print axioms providesWord
#print axioms rounds_ok
#print axioms linkedCalls_ok

end LeanExe.X86.Native.Typed
