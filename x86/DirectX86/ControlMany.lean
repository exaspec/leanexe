module

public import DirectX86.ControlLinked
public import DirectX86.ControlBatch

/-! A checked caller may issue arbitrarily many sequential calls. Its
client reserves the maximum stack footprint and enough budget for
each callee separately, since a successful RET refunds that charge. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

theorem manyCalls {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (cert : Control.Batch m im i fn)
    (targets : Control.Targets m im e pos fn.body) :
    ManyCalls m im e pos i fn := by
  obtain ⟨text, entries⟩ := im
  obtain ⟨entry, here, n, body, valid, params, locals, results, ⟨steps⟩⟩ := cert
  obtain ⟨reject, stop, size, space, checks, frame, mapped⟩ :=
    linkedFrame image same lookup here valid
  refine ⟨_, here, reject, ?_⟩
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro args
  obtain ⟨_, word, _⟩ := steps.result targets lookup params locals results args
  refine ⟨_, word, word.continues (fn := fn) (List.getElem?_eq_none (by omega))
    (by simpa using lookup) rfl, ?_⟩
  intro X a v base count sp bp low p q balance caller scratch
    setup reserve below depth vec policy paid room existsSlot
  obtain ⟨vs, exactResult, run⟩ := steps.result targets lookup params locals results
    (Copy.placed scratch args fn.numParams)
  unfold WordResult at exactResult
  rw [arguments_placed] at exactResult
  rw [word.unique exactResult]
  exact run.invoke frame mapped checks space setup reserve (by omega) depth vec policy
    paid room existsSlot

#print axioms manyCalls

end LeanExe.X86.Link
