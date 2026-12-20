module

public import DirectX86.ControlMany

/-! Compute verified call targets in dependency order without relying
on their order in the module. A function can use a certificate from an
earlier round. A cycle cannot discharge its own proof obligation. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link

def dependencies (m : Module) (prev : List Bool) (p : Program) : Bool :=
  p.all fun op => match op with
    | .call idx => prev[idx-m.imports.length]?.getD false
    | _ => true

def graph (m : Module) (im : Image) : Nat → List Bool
  | 0 => []
  | d+1 =>
    let prev := graph m im d
    m.funcs.zipIdx.map fun (fn,i) =>
      im.verifyCall m i fn || (dependencies m prev fn.body && (batch m im i fn).isSome)

def linked (m : Module) (im : Image) (i : Nat) (fn : Function) : Bool :=
  (batch m im i fn).isSome && dependencies m (graph m im m.funcs.length) fn.body

variable {m : Module} {im : Image} {e : Disk} {pos i : Nat} {fn : Function}

private theorem dependencies_ok {prev : List Bool} {p : Program}
    (sound : ∀ j f, m.funcs[j]? = some f → prev[j]? = some true → Callable m im e pos j f)
    (ok : dependencies m prev p = true) :
    Targets m im e pos p := by
  intro j f mem lookup
  have valid := List.all_eq_true.mp ok (.call (m.imports.length+j)) mem
  change prev[m.imports.length+j-m.imports.length]?.getD false = true at valid
  rw [Nat.add_sub_cancel_left] at valid
  apply sound j f lookup
  cases eq : prev[j]? with
  | none => rw [eq] at valid; contradiction
  | some b => rw [eq] at valid; exact congrArg some valid

theorem graph_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size) (d : Nat) :
    ∀ j f, m.funcs[j]? = some f → (graph m im d)[j]? = some true →
      Callable m im e pos j f := by
  induction d with
  | zero => intro j f h ok; simp [graph] at ok
  | succ d ih =>
    intro j f lookup yes
    simp only [graph, List.getElem?_map, List.getElem?_zipIdx, lookup, Option.map_some,
      Nat.zero_add, Option.some.injEq] at yes
    unfold Callable
    split
    · exact Image.call image same lookup (by assumption)
    · rename_i no
      have pair := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp yes).resolve_left no)
      exact manyCalls image same lookup (Option.get _ pair.2) (dependencies_ok ih pair.1)

theorem linked_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (checked : linked m im i fn = true) :
    ManyCalls m im e pos i fn := by
  obtain ⟨plan, rest⟩ := Bool.and_eq_true_iff.mp checked
  exact manyCalls image same lookup (Option.get _ plan)
    (dependencies_ok (graph_ok image same m.funcs.length) rest)

#print axioms graph_ok
#print axioms linked_ok

end LeanExe.X86.Native.Control
