module

public import DirectX86.RecognizeProof
public import DirectX86.StackInvoke

/-! Recover the expression and copy proofs directly from successful
compilation. No verifier for a particular file is assumed. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Link

structure CheckedExpression (m : Wasm.Module) (fn : Wasm.Function) (idx : Nat)
    (t : Slot.Expr) (text : List UInt8) (off size charge : Nat) : Prop where
  room : fn.params.length < size / 8
  source : Slot.Signature fn fn.params.length t
  checks : Copy.Checks fn.params.length
  function : Slot.ImplementsFunction m idx (size / 8) fn.params.length t.steps
    (t.bytes fn.params.length) t
  frame : FrameContract fn 0 size charge ((text.drop off).take 17)
    ((text.drop (off+17)).take 21)
    ((text.drop (off + exitAt fn.params.length (t.bytes fn.params.length))).take 21)
  window : (text.drop (off+38)).take (Slot.stackBytes fn.params.length t).length =
    Slot.stackBytes fn.params.length t

theorem compile_checked_expression {m : Wasm.Module} {depth i : Nat}
    {fn : Wasm.Function} {t : Slot.Expr} {image : Image}
    (h : compile m depth = .ok image) (atFn : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length + i) fn.numParams = none)
    (parsed : Slot.recognize fn = some t) :
    let idx := m.imports.length + i
    let len := exitAt fn.params.length (t.bytes fn.params.length) + 21
    ∃ off, image.entries[idx]? = some off ∧
      off + len = image.entries[idx+1]?.getD image.code.size ∧ off + len ≤ image.code.size ∧
      CheckedExpression m fn idx t image.code.data.toList off
        (readWord image.code (off+34)) (readWord image.code (off+1)) := by
  have layout := (compile_function h atFn).1
  have proof := compile_expression h atFn stack
  simp only [extraWords, stack, Image.frameOK] at layout
  split at layout
  next => contradiction
  next off entry =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop] at layout
    simp only [Image.expressionOK, parsed, entry, Bool.and_eq_true, beq_iff_eq,
      Slot.checkExpr, decide_eq_true_eq, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop] at proof
    obtain ⟨⟨⟨⟨⟨room, valid⟩, inputs⟩, result⟩, full⟩, same⟩ := proof
    let k := fn.params.length
    let len := exitAt k (t.bytes k) + 21
    have count : (Slot.stackBytes k t).length = 15*k + (t.bytes k).length + 19 := by
      simp only [Slot.stackBytes, List.length_append, Copy.argLength]
      rw [← Nat.add_assoc]
      rfl
    have endEq : off + len = image.entries[m.imports.length+i+1]?.getD image.code.size := by
      rw [← full, show (Slot.stackBytes fn.params.length t).length = _ from count]
      unfold len exitAt Copy.exitOffset
      omega
    have fit := layout.1.2
    rw [← endEq] at fit
    rw [show off + 17 - off = 17 by omega, show off + 38 - (off+17) = 21 by omega,
      ← endEq, show off + len - 21 = off + exitAt k (t.bytes k) by unfold len; omega,
      show off + len - (off + exitAt k (t.bytes k)) = 21 by unfold len; omega] at layout
    rw [Nat.add_sub_cancel_left] at same
    have sig := Slot.recognized parsed
    exact ⟨off, entry, endEq, fit, room, sig, ⟨inputs, result⟩,
      Slot.Expr.function atFn sig valid, frameContract layout.2, same⟩

#print axioms compile_checked_expression

end LeanExe.X86.Native
