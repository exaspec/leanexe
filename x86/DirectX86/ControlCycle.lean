module

public import DirectX86.ControlReach

/-! Check every body before taking a recursive edge. The induction
uses the interpreter's remaining fuel. At zero depth a CALL cannot
return, so no recursive contract or descendant mapping is required. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link

/-- Select the finite-depth proof for callers that reach a cycle. -/
def recursive (m : Module) (fn : Function) : Bool :=
  let edges := m.funcs.map sites
  let closed := (List.range m.funcs.length).foldl
    (fun prev _ => edges.map (dependencies m prev)) []
  !dependencies m closed (sites fn)

def allBodies (m : Module) (im : Image) : Bool :=
  m.funcs.zipIdx.all fun (f,i) => im.verifyCall m i f || (inspectRoute m im i f).isSome

variable {m : Module} {im : Image} {e : Disk} {pos i : Nat} {fn : Function}

theorem allBodies.body (ok : allBodies m im = true) (lookup : m.funcs[i]? = some fn)
    (stack : im.verifyCall m i fn ≠ true) : (inspectRoute m im i fn).isSome = true :=
  (Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok (fn, i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr lookup))).resolve_left stack

theorem readyAtDepth (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (ok : allBodies m im = true) (d : Nat) :
    ∀ p, ReadyTargets m im e pos p (.limit d) := by
  induction d with
  | zero =>
    intro p j f mem lookup live
    exact False.elim (live rfl)
  | succ d ih =>
    intro p j f mem lookup live
    change Usable m im e pos j f (.limit d) ∧
      Returns m (m.imports.length+j) f.numParams (.limit d)
    by_cases total : im.verifyCall m j f = true
    · have code := Image.call image same lookup total
      refine ⟨by rw [Usable, ite_eq_left total]; exact code, Returns.total lookup ?_⟩
      intro ws
      obtain ⟨_, _, _, _, _, _, run⟩ := code
      obtain ⟨z, word, _⟩ := run ws
      exact ⟨z, word⟩
    · let plan := Option.get _ (allBodies.body ok lookup total)
      have deps := ih (sites f)
      have exec := movingCallsOfTargets image same lookup plan deps
      exact ⟨exec.usable total, Settles.packed_returns (plan.run deps).1 lookup plan.locals plan.uniform plan.results⟩

theorem recursiveCalls (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (stack : im.verifyCall m i fn ≠ true)
    (ok : allBodies m im = true) (d : Nat) :
    MovingCalls m im e pos i fn (.limit d) :=
  movingCallsOfTargets image same lookup (Option.get _ (allBodies.body ok lookup stack))
    (readyAtDepth image same ok d _)

#print axioms readyAtDepth
#print axioms recursiveCalls

end LeanExe.X86.Native.Control
