module

public import DirectX86.EnterRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}

structure Edges (v : View) (fn : Function) (start stop : Nat)
    (first last : Builder) : Prop where
  locals : v.frame.locals = fn.params ++ fn.locals
  results : v.frame.results = fn.results
  capacity : v.frame.locals.length ≤ v.slots
  size : readWord v.image.code (start+34) = reserve v.slots
  init : ∃ head middle, head.code.size = start+38 ∧
    Seen v (fillLocals fn) head () middle ∧ middle.code.size = first.code.size
  finish : ∃ exit, Seen v (outbound v.frame) last () exit ∧ exit.code.size + 21 = stop

theorem Edges.slots {start stop : Nat} (h : Edges v fn start stop a b) :
    8*v.slots ≤ readWord v.image.code (start+34) := h.size.symm ▸ reserve_slots _

theorem surround {α : Type} {act : Build α} {u : α} {first last : Builder}
    (past : Complete a)
    (front : (enter fn).run a = .ok (f,first))
    (code : act.run first = .ok (u,last)) (steady : Stays body act)
    (leaveRun : (leave f n).run last = .ok ((),b))
    (suffix : Suffix whole b z im)
    {amount : Nat} (fits : readWord im.code (a.code.size+34) < 2^31)
    (refund : Execution.chunk im (b.code.size-21) 21 =
      restoreBytes amount (readWord im.code (a.code.size+34))) :
    ∃ slots, let v : View := ⟨f,im,z,slots⟩
      Edges v fn a.code.size b.code.size first last ∧ Seen v act first u last := by
  rw [leave_eq] at leaveRun
  obtain ⟨_, exit, out, refunds⟩ := build_bind leaveRun
  have frontSpan := Stays.enter_t _ front
  have middle := steady code
  have after := Stays.outbound_t _ out
  have firstOK := frontSpan.complete past
  have lastOK := middle.complete firstOK
  obtain ⟨suf, endPos, small, restore⟩ := release_info refunds (after.complete lastOK) suffix
  have same : readWord im.code (a.code.size+34) = reserve exit.slots := by
    rw [endPos, Nat.add_sub_cancel] at refund
    exact restore_size fits small (refund.symm.trans restore.eq)
  obtain ⟨head, span, size, slots, run⟩ := enter_split front
  obtain ⟨_, mid, fill, marks⟩ := build_bind run
  obtain ⟨budget, restorePos, locals, results, sameCode⟩ := fields_info marks
  have initSpan := Stays.fillLocals_t _ fill
  have marksSpan := Stays.fields_t _ _ _ marks
  have midSuf := suf.before after.body
  have startSuf := midSuf.before middle.body
  have free : Clear (ending f) head := by
    intro i hi
    exact show outside f i from ⟨.inr (by omega), .inr (by omega)⟩
  have range : Span (ending f) head first := initSpan.body.trans marksSpan.body
  have ready := range.clear free
  have limit := after.slots rfl
  have bound := Nat.le_trans (middle.slots rfl) limit
  have cap : f.locals.length ≤ exit.slots := by
    rw [locals, ← slots]
    exact Nat.le_trans (range.slots rfl) bound
  refine ⟨exit.slots, ⟨locals, results, cap, same, ?_, ?_⟩, code, firstOK, ready, midSuf, limit⟩
  · exact ⟨head, mid, size, ⟨fill, span.complete past, free, startSuf.before marksSpan.body,
      Nat.le_trans (marksSpan.slots rfl) bound⟩, sameCode.symm⟩
  · exact ⟨exit, ⟨out, lastOK, middle.body.clear ready, suf, Nat.le_refl _⟩, endPos.symm⟩

#print axioms surround

end LeanExe.X86.Native.Interval
