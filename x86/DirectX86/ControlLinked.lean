module

public import DirectX86.ControlPlan

/-! Recover the entry and exit contracts and the entire installed body
once for single calls, successive calls and structured native paths. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

theorem linkedFrame {text : ByteArray} {entries : Array Nat} {m : Module} {e : Disk}
    {pos i off n : Nat} {fn : Function} {body : List UInt8}
    (image : compile m = .ok ⟨text, entries⟩) (same : text.data.toList = e.bytes pos text.size)
    (lookup : m.funcs[i]? = some fn)
    (here : entries[m.imports.length+i]? = some off)
    (valid : checkFlow text entries (m.imports.length+i) fn.numParams n body = true) :
    let idx := m.imports.length+i
    let stop := entries[idx+1]?.getD text.size
    let size := readWord text (off+34)
    let charge := readWord text (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    off+(exitAt fn.numParams body+21) = stop ∧ size/8 = n ∧ fn.numParams < n ∧
    Copy.Checks fn.numParams ∧
    FrameContract fn (extraWords m idx fn) size charge (e.bytes (pos+off) 17)
      (e.bytes (pos+off+17) 21) (e.bytes (pos+off+exitAt fn.numParams body) 21) ∧
    e.codeSlice (pos+off+38) (Copy.window fn.numParams body).length =
      Copy.window fn.numParams body := by
  obtain ⟨entry, atEntry, _, fits, frame, reject⟩ := image_frame image same lookup
  have eq : entry = off := Option.some.inj (atEntry.symm.trans here)
  subst entry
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
  exact ⟨reject, stop, size, space, ⟨get, put⟩, frame, mapped⟩

#print axioms linkedFrame

end LeanExe.X86.Link
