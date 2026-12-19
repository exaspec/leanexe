module

public import DirectX86.CompiledFrame
public import DirectX86.RegisterCall

/-! Recover the full register window and both frame transitions from
ordinary compilation success and installation of the object text. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Runtime LeanExe.X86.Register

theorem copies_for_register {k : Nat} (h : k ≤ 3) : Copy.Checks k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel

theorem image_register_code {text : ByteArray} {m : Wasm.Module} {exe : Disk} {code : Nat}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat} {t : Tree fn.numParams}
    (image : compile m = .ok ⟨text, entries⟩)
    (same : text.data.toList = exe.bytes code text.size)
    (atFn : m.funcs[i]? = some fn)
    (sel : selected m (m.imports.length+i) fn.numParams = some t) :
    let k := fn.numParams
    let idx := m.imports.length+i
    let len := exitAt k (body t) + 21
    ∃ off, entries[idx]? = some off ∧
      off + len = entries[idx+1]?.getD text.size ∧ off + len ≤ text.size ∧
      let pos := code + off
      let size := readWord text (off+34)
      let charge := readWord text (off+1)
      FrameContract fn (peak t) size charge (exe.bytes pos 17) (exe.bytes (pos+17) 21)
        (exe.bytes (pos + exitAt k (body t)) 21) ∧
      exe.codeSlice (pos+38) (Copy.window k (body t)).length = Copy.window k (body t) ∧
      RejectsLinked exe pos len size charge := by
  obtain ⟨off, entry, _, fit, frame, reject⟩ := image_frame image same atFn
  have ok := compile_register image atFn sel
  simp only [Image.registerOK, entry, Bool.and_eq_true, beq_iff_eq, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left] at ok
  let k := fn.numParams
  let bytes := argumentsBytes k ++ (body t ++ Copy.normalBytes k)
  let endPos := exitAt k (body t)
  have count : bytes.length = 15*k + (body t).length + 19 := by
    simp only [bytes, List.length_append, Copy.argLength]
    rw [← Nat.add_assoc]
    rfl
  have full : off + (endPos + 21) = entries[m.imports.length+i+1]?.getD text.size := by
    rw [← ok.1]
    change off + (endPos + 21) = off + 38 + bytes.length + 41
    unfold endPos exitAt Copy.exitOffset
    omega
  rw [← full] at fit reject frame
  simp only [extraWords, sel] at frame
  rw [show off + (endPos + 21) - 21 = off + endPos by omega, ← Nat.add_assoc] at frame
  rw [Nat.add_sub_cancel_left] at reject
  refine ⟨off, entry, full, fit, frame, ?_, reject⟩
  have eq : (text.data.toList.drop (off+38)).take bytes.length = bytes := ok.2
  have bound : off+38+bytes.length ≤ text.size := by
    unfold endPos exitAt Copy.exitOffset at fit
    omega
  rw [same, exe.sliceBytes _ _ _ _ bound, ← Nat.add_assoc] at eq
  rw [Disk.codeSlice, Copy.windowLength, ← count, eq]
  simp only [bytes, k, Copy.window, List.map_append]

#print axioms image_register_code

theorem Artifacts.register_code {src : ByteArray} {m : Wasm.Module} {obj exe : Disk}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat} {t : Tree fn.numParams}
    (files : Artifacts src m obj exe) (image : compile m = .ok ⟨obj.text, entries⟩)
    (atFn : m.funcs[i]? = some fn)
    (sel : selected m (m.imports.length+i) fn.numParams = some t) :
    let k := fn.numParams
    let idx := m.imports.length+i
    let len := exitAt k (body t) + 21
    ∃ code off, locate obj exe .code = some code ∧ entries[idx]? = some off ∧
      off + len = entries[idx+1]?.getD (obj.length 1) ∧ off + len ≤ obj.length 1 ∧
      let pos := code + off
      let size := readWord obj.text (off+34)
      let charge := readWord obj.text (off+1)
      FrameContract fn (peak t) size charge (exe.bytes pos 17) (exe.bytes (pos+17) 21)
        (exe.bytes (pos + exitAt k (body t)) 21) ∧
      exe.codeSlice (pos+38) (Copy.window k (body t)).length = Copy.window k (body t) ∧
      RejectsLinked exe pos len size charge := by
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have length : obj.text.size = obj.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← length] at same
  obtain ⟨off, result⟩ := image_register_code image same atFn sel
  refine ⟨code, off, loc, ?_⟩
  simpa only [length] using result

#print axioms Artifacts.register_code

end LeanExe.X86.Link
