module

public import DirectX86.ControlMoving

/-! Certify structured callees bottom-up, including callees with loops.
At each depth the source shape and native execution are proved together.
The reservation supplies no premise about a callee's behavior. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link

variable {m : Module} {im : Image} {e : Disk} {pos : Nat}

def Proved (m : Module) (im : Image) (e : Disk) (pos : Nat) (prev : List Bool) : Prop :=
  ∀ j fn, m.funcs[j]? = some fn → prev[j]? = some true →
    Usable m im e pos j fn ∧ Returns m (m.imports.length+j) fn.numParams

theorem Proved.ready {prev : List Bool} {p : Program}
    (sound : Proved m im e pos prev) (ok : dependencies m prev p = true) :
    ReadyTargets m im e pos p .unlimited := by
  intro j f mem lookup _
  have valid := List.all_eq_true.mp ok (.call (m.imports.length+j)) mem
  change prev[m.imports.length+j-m.imports.length]?.getD false = true at valid
  rw [Nat.add_sub_cancel_left] at valid
  apply sound j f lookup
  cases eq : prev[j]? with
  | none => rw [eq] at valid; contradiction
  | some b => rw [eq] at valid; exact congrArg some valid

theorem rounds_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size) (d : Nat) :
    Proved m im e pos (rounds m im d) := by
  induction d with
  | zero => intro j f h ok; simp [rounds] at ok
  | succ d ih =>
    intro j f lookup yes
    simp only [rounds, List.getElem?_map, List.getElem?_zipIdx, lookup, Option.map_some,
      Nat.zero_add, Option.some.injEq] at yes
    by_cases total : im.verifyCall m j f = true
    · have leaf : Callable m im e pos j f := by
        rw [Callable, ite_eq_left total]
        exact Image.call image same lookup total
      refine ⟨leaf.usable, Returns.total lookup ?_⟩
      intro ws
      obtain ⟨z, word, _⟩ := leaf.value ws
      exact ⟨z, word⟩
    obtain ⟨prev, valid⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp yes).resolve_left total)
    let plan := Option.get _ valid
    have targets := ih.ready prev
    have run := movingCallsOfTargets image same lookup plan targets
    exact ⟨run.usable total, Settles.packed_returns (plan.run targets).1 lookup plan.locals plan.uniform plan.results⟩

#print axioms rounds_ok

end LeanExe.X86.Native.Control

namespace LeanExe.X86.Link
open LeanExe.X86.Native

theorem movingCalls {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (ok : (Control.routed m im i fn).isSome = true) :
    MovingCalls m im e pos i fn := by
  unfold Control.routed at ok
  split at ok
  · exact movingCallsOfTargets image same lookup (Option.get _ ok)
      ((Control.rounds_ok image same _).ready (by assumption))
  · contradiction

#print axioms movingCalls

end LeanExe.X86.Link
