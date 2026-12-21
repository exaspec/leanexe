module

public import DirectX86.RefundRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}

def fillLocals (fn : Function) : Build Unit := do
  if directFrame fn then
    raw (argumentsBytes fn.params.length)
    for i in [:fn.locals.length] do
      constant (fn.params.length+i) 0
  else
    raw [0x48,0x89,0xe7]
    if !fn.params.isEmpty then
      raw ([0xb9] ++ word fn.params.length ++ [0xf3,0x48,0xa5])
    if !fn.locals.isEmpty then
      raw ([0x31,0xc0,0xb9] ++ word fn.locals.length ++ [0xf3,0x48,0xab])

def fields (fn : Function) (p q : Nat) : Build Frame := do
  return ⟨p, q, ← fresh, ← fresh, ← fresh, ← fresh, fn.params ++ fn.locals, fn.results⟩

open Stays in
theorem Stays.fillLocals_t (fn : Function) : Stays body (fillLocals fn) := by
  unfold fillLocals
  range_steps

open Stays in
theorem Stays.fields_t (fn : Function) (p q : Nat) : Stays body (fields fn p q) := by
  unfold fields
  span_steps

theorem fields_info (run : (fields fn p q).run a = .ok (f,b)) :
    f.budgetPos = p ∧ f.reservePos = q ∧ f.locals = fn.params ++ fn.locals ∧
    f.results = fn.results ∧ b.code.size = a.code.size := by
  cases run
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem enter_split (run : (enter fn).run a = .ok (f,b)) :
    ∃ head, Span whole a head ∧ head.code.size = a.code.size + 38 ∧
      head.slots = (fn.params ++ fn.locals).length ∧
      (fillLocals fn >>= fun _ => fields fn (a.code.size+1) (a.code.size+34)).run head =
        .ok (f,b) := by
  simp only [enter] at run
  split at run
  · contradiction
  obtain ⟨_, _, reset, run⟩ := build_bind run
  obtain ⟨_, _, first, run⟩ := build_bind run
  obtain ⟨_, _, budget, run⟩ := build_bind run
  obtain ⟨_, _, guard, run⟩ := build_bind run
  obtain ⟨_, _, saves, run⟩ := build_bind run
  obtain ⟨_, _, reserve, run⟩ := build_bind run
  obtain ⟨_, head, last, run⟩ := build_bind run
  refine ⟨head, ?_, ?_, ?_, ?_⟩
  · exact (Stays.slots_reset _ reset).trans <| (Stays.raw_t _ first).trans <|
      (Stays.here_t budget).trans <| (Stays.raw_t _ guard).trans <|
      (Stays.raw_t _ saves).trans <| (Stays.here_t reserve).trans (Stays.raw_t _ last)
  all_goals
    cases reset; cases first; cases budget; cases guard; cases saves; cases reserve; cases last
  · simp only [length, List.length_append, List.length_cons,
      List.length_nil, word, Native.le, List.length_map, List.length_range]
  · rfl
  · simp only [TextBuffer.size_bytes, length, List.length_append, List.length_cons,
      List.length_nil, word, Native.le, List.length_map, List.length_range] at run ⊢
    by_cases direct : directFrame fn = true
    · simp only [fillLocals, fields, direct, ↓reduceIte, bind_assoc, pure_bind] at run ⊢
      exact run
    · by_cases params : (!fn.params.isEmpty) = true <;>
        by_cases locals : (!fn.locals.isEmpty) = true <;>
        simp only [fillLocals, fields, direct, params, locals, Bool.false_eq_true, ↓reduceIte,
          bind_assoc, pure_bind] at run ⊢ <;> exact run

#print axioms enter_split

end LeanExe.X86.Native.Interval
