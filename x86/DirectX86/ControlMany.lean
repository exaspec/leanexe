module

public import DirectX86.ControlBatch

/-! A checked caller may issue arbitrarily many sequential calls. Its
client reserves the maximum stack footprint and enough budget for
each callee separately, since a successful RET refunds that charge. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def ManyCalls (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let endPos := im.entries[idx+1]?.getD im.code.size
  ∃ entry, im.entries[idx]? = some entry ∧
    let size := readWord im.code (entry+34)
    let charge := readWord im.code (entry+1)
    RejectsLinked e (pos+entry) (endPos-entry) size charge ∧
    ∀ args, ∃ y, WordResult m idx fn.numParams args y ∧ Continues m idx fn.numParams args y ∧
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low p q balance : U64} {caller scratch : Words},
        MappedCall e (pos+entry) (endPos-entry) size (size/8) X a v (base+entry) count sp bp p q
          balance caller args scratch →
        Control.Available m im e pos X v base bp low p (balance - Bits.ofNat 64 charge) fn.body →
        base+endPos ≤ low.toNat → low.toNat ≤ bp.toNat →
        (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge ≤ balance.toNat →
        fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

theorem manyCalls {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (cert : Control.Batch m im i fn) :
    ManyCalls m im e pos i fn := by
  obtain ⟨text, entries⟩ := im
  obtain ⟨entry, here, n, body, valid, params, locals, results, steps⟩ := cert
  obtain ⟨off, atEntry, _, fits, frame, reject⟩ := image_frame image same lookup
  have eq : off = entry := Option.some.inj (atEntry.symm.trans here)
  subst entry
  refine ⟨_, here, reject, ?_⟩
  simp only [checkFlow, here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left] at valid
  obtain ⟨⟨⟨⟨⟨stop, size⟩, space⟩, get⟩, put⟩, bytes⟩ := valid
  have within : off+38 + (argumentsBytes fn.numParams ++
      (body ++ Copy.normalBytes fn.numParams)).length ≤ text.size := by
    have extent : exitAt fn.numParams body = 38 + (15*fn.numParams + body.length + 39) := rfl
    have normal : (Copy.normalBytes fn.numParams).length = 19 := rfl
    simp only [List.length_append, Copy.argLength, normal]
    omega
  rw [same, e.sliceBytes _ _ (off+38) _ within, ← Nat.add_assoc pos off 38] at bytes
  have mapped : e.codeSlice (pos+off+38) (Copy.window fn.numParams body).length =
      Copy.window fn.numParams body := by
    unfold Disk.codeSlice Copy.window
    simp only [List.length_append, List.length_map] at bytes ⊢
    rw [bytes, List.map_append, List.map_append]
  rw [← stop, show off + (exitAt fn.numParams body + 21) - 21 =
    off + exitAt fn.numParams body by omega, ← Nat.add_assoc] at frame
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro args
  obtain ⟨_, word, _⟩ := steps.result image same lookup params locals results args
  refine ⟨_, word, word.continues (fn := fn) (List.getElem?_eq_none (by omega))
    (by simpa using lookup) rfl, ?_⟩
  intro X a v base count sp bp low p q balance caller scratch
    setup reserve below depth vec policy paid room existsSlot
  obtain ⟨vs, exactResult, run⟩ := steps.result image same lookup params locals results
    (Copy.placed scratch args fn.numParams)
  unfold WordResult at exactResult
  rw [arguments_placed] at exactResult
  rw [word.unique exactResult]
  exact run.invoke frame mapped ⟨get, put⟩ space setup reserve (by omega) depth vec policy
    paid room existsSlot

#print axioms manyCalls

end LeanExe.X86.Link
