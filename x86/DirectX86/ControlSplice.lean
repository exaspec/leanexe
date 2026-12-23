module

public import DirectX86.ControlProgram

/-! Splice the result of a real call into a linear caller, at any live
operand depth. The two interval certificates and the source continuation
share the same intermediate slot vectors. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

theorem slot_args (ws : Words) (k h count : Nat) :
    Linear.values k ws (h+count) =
      (arguments count (fromSlot ws (k+h))).reverse ++ Linear.values k ws h := by
  induction count with
  | zero => simp [arguments]
  | succ count ih =>
    rw [← Nat.add_assoc, Linear.values, ih]
    simp [arguments, List.range_succ, fromSlot, Nat.add_assoc]

theorem slot_result (ws : Words) (k h : Nat) (y : UInt64) :
    frame k (h+1) (put ws (k+h) y) = ⟨arguments k ws, [], .i64 y :: Linear.values k ws h⟩ := by
  simp only [frame, Linear.arguments_keep (Nat.le_add_right _ _), Linear.values,
    Linear.values_put (Or.inr (Nat.le_refl _))]
  simp [put]

structure Splice (fn : Function) (k n h idx count : Nat)
    (p q : Program) (before after : Linear.Effect) : Prop where
  params : fn.params = List.replicate k .i64
  locals : fn.locals = []
  results : fn.results = [.i64]
  body : fn.body = p ++ .call idx :: q
  pre : Linear.analyze k n 0 p = some before
  args : before.height = h+count
  post : Linear.analyze k n (h+1) q = some after
  result : after.height = 1

variable {fn : Function} {k n h idx count i : Nat} {p q : Program}
  {before after : Linear.Effect} {m : Module}

theorem Splice.run (s : Splice fn k n h idx count p q before after)
    (lookup : m.funcs[i]? = some fn) (ws : Words)
    (callee : ∀ args, ∃ y, WordResult m idx count args y ∧ Continues m idx count args y) :
    ∃ us y vs, Interval n ws us before.code before.steps ∧
      WordResult m idx count (fromSlot us (k+h)) y ∧
      Interval n (put us (k+h) y) vs after.code after.steps ∧
      WordResult m (m.imports.length+i) k ws (vs k) := by
  obtain ⟨us, first⟩ := Linear.analyze_ok m s.pre ws
  obtain ⟨y, result, cont⟩ := callee (fromSlot us (k+h))
  obtain ⟨vs, last⟩ := Linear.analyze_ok m s.post (put us (k+h) y)
  refine ⟨us, y, vs, first.native, result, last.native, ?_⟩
  obtain ⟨extra, more⟩ := cont
  refine ⟨extra+1, ?_⟩
  intro α f st host
  rw [← Nat.add_assoc]
  have gate : exec (f+extra+2) m st (frame k 0 ws) (p ++ .call idx :: q) host =
      exec (f+extra+2) m st (frame k before.height us) (.call idx :: q) host :=
    first.wasm (f+extra+1) st host _
  rw [s.args] at gate
  have resume : exec (f+extra+2) m st (frame k (h+count) us) (.call idx :: q) host =
      exec (f+extra+2) m st (frame k (h+1) (put us (k+h) y)) q host := by
    rw [slot_result, frame, slot_args]
    exact more f st host _ _ _ _
  have finish : exec (f+extra+2) m st (frame k (h+1) (put us (k+h) y)) q host =
      .Fallthrough st (frame k after.height vs) := last.exec (f+extra+1) st host
  have body : exec (f+extra+2) m st (fn.toLocals (arguments k ws)) fn.body host =
      .Fallthrough st (frame k 1 vs) := by
    have init : fn.toLocals (arguments k ws) = frame k 0 ws := by
      simp [Function.toLocals, s.locals, frame, Linear.values]
    rw [init, s.body, gate, resume, finish, s.result]
  have len : fn.numParams = (arguments k ws).reverse.length := by
    simp [Function.numParams, s.params, arguments]
  have other : m.imports[m.imports.length+i]? = none := List.getElem?_eq_none (by omega)
  change Wasm.run (f+extra+2) _ _ _ _ _ = _
  simp only [Wasm.run, other, Nat.add_sub_cancel_left, lookup, len,
    List.take_length, List.reverse_reverse, body, s.results, frame, Linear.values,
    List.length_cons, List.length_nil, List.drop_length, List.append_nil,
    List.take_succ_cons, List.take_zero, Nat.add_zero]

#print axioms slot_args
#print axioms slot_result
#print axioms Splice.run

end LeanExe.X86.Native.Control
