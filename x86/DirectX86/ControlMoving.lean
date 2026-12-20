module

public import DirectX86.ControlLinked
public import DirectX86.ControlRouted

/-! An installed native path for terminating source executions whose
structured control flow includes direct calls. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def MovingCalls (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function)
    (lim : Control.Depth := .unlimited) : Prop :=
  let idx := m.imports.length+i
  let endPos := im.entries[idx+1]?.getD im.code.size
  ∃ entry, im.entries[idx]? = some entry ∧
    let size := readWord im.code (entry+34)
    let charge := readWord im.code (entry+1)
    RejectsLinked e (pos+entry) (endPos-entry) size charge ∧
    ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {args : Words} {y : UInt64},
      lim.allows fuel → run fuel m idx st (arguments fn.numParams args).reverse host =
        .Success [.i64 y] st →
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low p q balance : U64} {caller scratch : Words},
        MappedCall e (pos+entry) (endPos-entry) size (size/8) X a v (base+entry) count sp bp p q
          balance caller args scratch →
        Control.Available m im e pos X v base bp low p (balance - Bits.ofNat 64 charge) (Control.sites fn) lim →
        base+endPos ≤ low.toNat → low.toNat ≤ bp.toNat →
        (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge ≤ balance.toNat →
        fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

theorem movingCallsOfTargets {lim : Control.Depth} {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (cert : Control.Routed m im i fn)
    (deps : Control.ReadyTargets m im e pos (Control.sites fn) lim) :
    MovingCalls m im e pos i fn lim := by
  obtain ⟨text, entries⟩ := im
  obtain ⟨entry, here, n, body, valid, _, locals, results, uniform, zeros, path⟩ := cert
  obtain ⟨reject, stop, size, space, checks, frame, mapped⟩ :=
    linkedFrame image same lookup here valid
  refine ⟨_, here, reject, ?_⟩
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro α host st fuel args y limit source X a v base count sp bp low p q balance caller scratch
    setup reserve below depth vec policy paid room existsSlot
  have complete : Control.Finish m ⟨text, entries⟩ e pos entry fn.numParams n body
      (Control.sites fn) (Copy.placed scratch args fn.numParams) y lim (fn.numParams+fn.locals.length) :=
    Control.Delivers.packed (scratch := scratch) (path deps).2 limit
      lookup locals uniform results zeros (Nat.le_of_lt space) source
  exact complete.invoke frame mapped checks space (Nat.le_add_right _ _) setup reserve (by omega) depth vec policy
    paid room existsSlot

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

theorem MovingCalls.usable {lim : Control.Depth} (ok : MovingCalls m im e pos i fn lim)
    (partialCall : im.verifyCall m i fn ≠ true) : Usable m im e pos i fn lim := by
  rw [Usable, ite_eq_right partialCall]
  obtain ⟨off, here, reject, run⟩ := ok
  refine ⟨off, here, reject, ?_⟩
  intro args y success X a v base count sp bp low p q balance caller scratch init space
  obtain ⟨α, host, st, fuel, limit, source⟩ := success
  obtain ⟨r, covers, backed⟩ := space
  exact run (args := args) limit source init
    ⟨r, fun j mem => covers j (List.mem_append_right _ mem), backed⟩

#print axioms movingCallsOfTargets
#print axioms MovingCalls.usable

end LeanExe.X86.Link
