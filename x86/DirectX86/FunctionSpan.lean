module

public import DirectX86.BodySpan
public import DirectX86.BodyPass

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {α β : Type} {a b c : Builder} {pol : Policy}
variable {f : Frame} {m : Module} {i d : Nat} {fn : Function}

theorem entered {fn : Function} (run : (enter fn).run a = .ok (f, b)) :
    f.budgetPos = a.code.size + 1 ∧ f.reservePos = a.code.size + 34 ∧
    f.locals = fn.params ++ fn.locals ∧ f.results = fn.results := by
  simp only [enter] at run
  split at run
  · contradiction
  obtain ⟨_, _, start, run⟩ := build_bind run
  cases start
  obtain ⟨_, _, reset, run⟩ := build_bind run
  cases reset
  obtain ⟨_, _, first, run⟩ := build_bind run
  cases first
  obtain ⟨_, _, budget, run⟩ := build_bind run
  cases budget
  obtain ⟨_, _, guard, run⟩ := build_bind run
  cases guard
  obtain ⟨_, _, saves, run⟩ := build_bind run
  cases saves
  obtain ⟨_, _, reserve, run⟩ := build_bind run
  cases reserve
  repeat' first | obtain ⟨_, _, _, run⟩ := build_bind run | split at run
  all_goals
    rw [StateT.run_pure] at run
    cases run
    simp only [TextBuffer.size_bytes, length, List.length_append, List.length_cons,
      List.length_nil, word, Native.le, List.length_map, List.length_range, and_self]

theorem Span.combine {fn : Function}
    (before : Span whole a b) (front : (enter fn).run b = .ok (f,c))
    {out} (rest : Span (ending f) c out) : Span whole a out := by
  obtain ⟨budget, reserve, _⟩ := entered front
  have lead := before.trans (Stays.enter_t fn front)
  refine ⟨Nat.le_trans lead.grows rest.grows, by intro; contradiction, ?_,
    fun l => rest.marks (lead.marks l), fun e => rest.links (lead.links e), ?_⟩
  · intro j hj _
    have pos := Nat.lt_of_lt_of_le hj before.grows
    have free : outside f j := ⟨.inl (by omega), .inl (by omega)⟩
    exact (rest.retains j (Nat.lt_of_lt_of_le hj lead.grows) free).trans (lead.retains j hj trivial)
  · intro p l edge
    rcases rest.fields edge with mid | ⟨lo,hi⟩
    · rcases lead.fields mid with old | ⟨lo,hi⟩
      · exact .inl old
      · exact .inr ⟨lo, Nat.le_trans hi rest.grows⟩
    · exact .inr ⟨Nat.le_trans lead.grows lo, hi⟩

namespace Stays

theorem function_t (m : Module) (i : Nat) (fn : Function) (d : Nat) :
    Stays whole (compileFunction m i fn d) := by
  intro a b _ run
  cases sel : selected m i fn.numParams with
  | none =>
    obtain ⟨_, _, _, _, _, _, label, frame, seq, valid, done⟩ := stack_body run sel
    refine Span.combine (mark_t _ label) frame ?_
    exact (sequence_t _ _ _ _ _ _ seq).body.trans
      ((end_t _ _ valid).trans (leave_t _ _ done))
  | some t =>
    obtain ⟨_, _, _, _, _, label, frame, _, done⟩ := register_body run sel
    refine Span.combine (mark_t _ label) frame ?_
    obtain ⟨_, _, size, done⟩ := build_bind done
    obtain ⟨_, _, valid, done⟩ := build_bind done
    exact (slot_t _ size).trans ((end_t _ _ valid).trans (register_t _ _ done))

theorem functions_t (m : Module) (d i : Nat) (fs : List Function) :
    Stays whole (functions m d i fs) := by
  induction fs generalizing i with
  | nil => exact ret _
  | cons f fs ih => exact bind (function_t m _ f d) (fun _ => ih (i+1))

theorem earlier_t (m : Module) (d i : Nat) : Stays whole (Native.earlier m d i) := by
  unfold Native.earlier stubPass
  with_reducible (repeat' first | apply functions_t | apply stub_t | span_step | intro)

theorem later_t (m : Module) (d i : Nat) : Stays whole (later m d i) :=
  functions_t _ _ _ _

end Stays

#print axioms Stays.function_t
#print axioms Stays.earlier_t

end LeanExe.X86.Native.Interval
