module

public import DirectX86.FrameRange
public import DirectX86.StackTypes

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}

theorem end_info {s : Option Stack} {ts : Stack}
    (run : (checkEnd ts s).run a = .ok ((),b)) :
    b = a ∧ (∀ t, s = some t → t = ts) := by
  simp only [checkEnd] at run
  split at run
  · contradiction
  rename_i valid
  cases run
  refine ⟨rfl, ?_⟩
  rintro t rfl
  simpa using valid

theorem Definition.edges {fn' : Function} {α : Type} {act : Build α} {u : α}
    {first last marked : Builder}
    (h : Definition m im z i fn a b)
    (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (label : (mark (m.imports.length+i)).run a = .ok ((),marked))
    (front : (enter fn').run marked = .ok (f,first))
    (code : act.run first = .ok (u,last)) (steady : Stays body act)
    (leaveRun : (leave f n).run last = .ok ((),b)) :
    ∃ slots, let v : View := ⟨f,im,z,slots⟩
      Edges v fn' a.code.size b.code.size first last ∧ Seen v act first u last := by
  obtain ⟨_, _, frame⟩ := Execution.frame_at built found h.entry
  have refund := frame.refund
  have size : readWord im.code (a.code.size+34) < 2^31 := by
    have lim := frame.bounded
    rw [frame.accounts] at lim
    omega
  have eq : marked.code.size = a.code.size := by rw [(marking label).2]
  rw [h.stop] at refund
  rw [← eq] at size refund ⊢
  exact surround ((Stays.mark_t (pol := whole) _ label).complete h.complete)
    front code steady leaveRun h.suffix size refund

structure StackCode (v : View) (m : Module) (fn : Function) (start stop : Nat)
    (first last : Builder) (s : Option Stack) : Prop extends Edges v fn start stop first last where
  body : Seen v (sequence m v.frame 4096 [returnsTo v.frame fn] [] fn.body) first s last
  endStack : ∀ t, s = some t → t = fn.results.reverse

theorem Definition.stack (h : Definition m im z i fn a b)
    (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (sel : selected m (m.imports.length+i) fn.numParams = none) :
    ∃ f slots first last s,
      StackCode ⟨f,im,z,slots⟩ m fn a.code.size b.code.size first last s := by
  obtain ⟨_, f, first, last, s, _, label, front, seq, good, done⟩ := stack_body h.run sel
  obtain ⟨rfl, valid⟩ := end_info good
  obtain ⟨slots, outer, inner⟩ :=
    h.edges built found label front seq (Stays.sequence_t _ _ _ _ _ _) done
  exact ⟨f, slots, first, _, s, outer, inner, valid⟩

#print axioms Definition.stack

end LeanExe.X86.Native.Interval
