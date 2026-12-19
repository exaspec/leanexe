module

public import DirectX86.CheckedExpression

/-! End-to-end compiler soundness for recognized stack functions. The
caller can use this rule on any unchanged installation of the payload,
including a position-independent mapping of the object itself. -/

@[expose] public section

namespace LeanExe.X86.Link

theorem Disk.sliceBytes (exe : Disk) (pos len off n : Nat) (fit : off + n ≤ len) :
    ((exe.bytes pos len).drop off).take n = exe.bytes (pos+off) n := by
  rw [show len = off + (n + (len - (off + n))) by omega, exe.split pos off,
    List.drop_left' (by simp [Disk.bytes]), exe.split _ n, List.take_left' (by simp [Disk.bytes])]

end LeanExe.X86.Link

namespace LeanExe.X86.Native
open LeanExe.X86.Link

theorem CheckedExpression.runs {m : Wasm.Module} {fn : Wasm.Function} {idx : Nat} {t : Slot.Expr}
    {text : List UInt8} {off size charge : Nat}
    (h : CheckedExpression m fn idx t text off size charge)
    {exe : Disk} {pos len : Nat} (bytes : exe.bytes pos len = text)
    (fits : off + (exitAt fn.params.length (t.bytes fn.params.length) + 21) ≤ len) :
    let k := fn.params.length
    RunsLinked exe (pos+off) (exitAt k (t.bytes k) + 21) size charge k (size / 8)
      (4 + t.steps + 2*k + 14) m idx := by
  let k := fn.params.length
  have lenEq : (Slot.stackBytes k t).length = 15*k + (t.bytes k).length + 19 := by
    simp only [Slot.stackBytes, List.length_append, Copy.argLength]
    rw [← Nat.add_assoc]
    rfl
  let finish := exitAt k (t.bytes k)
  have stop : off + (finish + 21) ≤ len := fits
  have extent : finish = 38 + (15*k + (t.bytes k).length + 39) := rfl
  have frame := h.frame
  have same := h.window
  change FrameContract fn 0 size charge _ _ ((text.drop (off+finish)).take 21) at frame
  rw [← bytes, exe.sliceBytes _ _ off 17 (by omega),
    exe.sliceBytes _ _ (off+17) 21 (by omega), exe.sliceBytes _ _ (off+finish) 21 (by omega),
    ← Nat.add_assoc pos off 17, ← Nat.add_assoc pos off finish] at frame
  change (text.drop (off+38)).take (Slot.stackBytes k t).length = Slot.stackBytes k t at same
  rw [← bytes, exe.sliceBytes _ _ (off+38) _ (by omega), ← Nat.add_assoc pos off 38] at same
  have mapped : exe.codeSlice (pos+off+38) (Copy.window k (t.bytes k)).length =
      Copy.window k (t.bytes k) := by
    rw [Disk.codeSlice, Copy.windowLength, ← lenEq, same]
    simp only [Slot.stackBytes, List.map_append, Copy.window]
  intro _ X a v start slots sp base p q balance caller args scratch layout policy enough params space
  obtain ⟨us, _, _, interval, run⟩ := h.function (Copy.placed scratch args k)
  rw [arguments_placed] at run
  exact ⟨us k, Copy.invoke frame policy enough (layout.layout mapped) h.checks
    params space h.room interval, run⟩

theorem Object.compiled_stack_call {src obj : ByteArray} {m : Wasm.Module} {i : Nat}
    {fn : Wasm.Function} {t : Slot.Expr}
    (hd : Wasm.Encoding.decode src = .ok m) (hc : compileObject src = .ok obj)
    (atFn : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length + i) fn.numParams = none)
    (parsed : Slot.recognize fn = some t) :
    let idx := m.imports.length + i
    let k := fn.params.length
    let len := exitAt k (t.bytes k) + 21
    ∃ image off, compile m = .ok image ∧ image.entries[idx]? = some off ∧
      off + len = image.entries[idx+1]?.getD image.code.size ∧ off + len ≤ image.code.size ∧
      let size := readWord image.code (off+34)
      let charge := readWord image.code (off+1)
      size % 16 = 8 ∧ k < size / 8 ∧ charge = size + 24 ∧ charge < 2^31 ∧
      ∀ (exe : Disk) (pos : Nat),
        exe.bytes pos image.code.size = (obj.data.toList.drop 64).take image.code.size →
        RunsLinked exe (pos+off) len size charge k (size / 8) (4 + t.steps + 2*k + 14) m idx := by
  obtain ⟨image, _, hi, _, _, payload, _⟩ := compiled_payload hd hc
  obtain ⟨off, entry, span, fit, checked⟩ := compile_checked_expression hi atFn stack parsed
  exact ⟨image, off, hi, entry, span, fit, checked.frame.alignment, checked.room,
    checked.frame.accounts, checked.frame.bounded,
    fun _ _ mapped => checked.runs (mapped.trans payload) fit⟩

#print axioms CheckedExpression.runs
#print axioms Object.compiled_stack_call

end LeanExe.X86.Native

namespace LeanExe.X86.Link
open LeanExe.X86.Native

/-- When the compiler image is known, the installed text supplies all
bytes. No additional check of copies, arithmetic or control flow. -/
theorem Artifacts.compiled_call {src : ByteArray} {m : Wasm.Module} {obj exe : Disk}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat} {t : Slot.Expr}
    (files : Artifacts src m obj exe) (compiled : Object.compileObject src = .ok obj.contents)
    (image : compile m = .ok ⟨obj.text, entries⟩)
    (atFn : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length + i) fn.numParams = none)
    (parsed : Slot.recognize fn = some t) :
    let idx := m.imports.length + i
    let k := fn.params.length
    let len := exitAt k (t.bytes k) + 21
    ∃ code off, locate obj exe .code = some code ∧ entries[idx]? = some off ∧
      off + len ≤ obj.length 1 ∧
      let size := readWord obj.text (off+34)
      let charge := readWord obj.text (off+1)
      size % 16 = 8 ∧ k < size / 8 ∧ charge = size + 24 ∧ charge < 2^31 ∧
      RunsLinked exe (code+off) len size charge k (size / 8) (4 + t.steps + 2*k + 14) m idx := by
  obtain ⟨im, off, hi, entry, _, fit, align, room, amount, bound, run⟩ :=
    Object.compiled_stack_call files.decoded compiled atFn stack parsed
  rw [image] at hi
  cases hi
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have length : obj.text.size = obj.length 1 := by simp [Disk.text, Disk.bytes]
  obtain ⟨_, _, _, _, _, _, _, _, ok, _⟩ := files.layout
  have payload : exe.bytes code obj.text.size =
      (obj.contents.data.toList.drop 64).take obj.text.size := by
    rw [length, ← same, Disk.text, Disk.contents, List.toList_data_toByteArray,
      List.toList_data_toByteArray, obj.sliceBytes 0 obj.size 64 (obj.length 1) ok]
  exact ⟨code, off, loc, entry, length ▸ fit, align, room, amount, bound, run exe code payload⟩

#print axioms Artifacts.compiled_call

end LeanExe.X86.Link
