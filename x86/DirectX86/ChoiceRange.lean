module

public import DirectX86.Cursor

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

namespace Stays

scoped macro "preserve" : tactic =>
  `(tactic| with_reducible (repeat' first
    | apply sequence_t | apply branch_t | apply exit_t | apply end_t | apply block_t
    | apply fault_t | apply plain_t | apply consume_t | range_step | intro))

end Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}
variable {d base : Nat} {ls : List Target} {s t : Stack} {prog : Program}
    {out : Option Stack} {op : Instruction}
variable {r : Scan} {x : Build Stack} {y : Build Unit}

open Stays

theorem Seen.consume {ts : Stack} (h : Seen v (Native.consume base s ts) a t b) :
    s = ts ++ t ∧ base ≤ t.length ∧ b = a := by
  have run := h.run
  simp only [Native.consume] at run
  split at run
  · rename_i good
    cases run
    obtain ⟨top,room⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨(List.take_append_drop ts.length s).symm.trans
      (congrArg (· ++ s.drop ts.length) (eq_of_beq top)), of_decide_eq_true room, rfl⟩
  · contradiction

theorem Seen.block {pa ra : Nat} {ps rs : Stack}
    (h : Seen v (checkBlock pa ra ps rs) a () b) :
    pa = 0 ∧ ps = [] ∧ ra = rs.length ∧ ra ≤ 1 ∧ b = a := by
  have run := h.run
  unfold checkBlock at run
  split at run
  · rename_i ok
    cases run
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2,rfl⟩
  · contradiction

theorem Seen.exitIfZero (h : Seen v (Native.exitIfZero v.frame base s l) a t b) :
    s = .i32 :: t ∧ base ≤ t.length ∧
      ∃ load test, Seen v (loadA (v.frame.locals.length+t.length)) a () load ∧
        Seen v (Native.raw [0x85,0xc0]) load () test ∧ Seen v (jcc 4 l) test () b := by
  unfold Native.exitIfZero at h
  obtain ⟨_,_,pop,h1⟩ := h.split (consume_t _ _ _) (by preserve)
  obtain ⟨eq,room,rfl⟩ := pop.consume
  obtain ⟨_,_,load,h2⟩ := h1.split (loadA_t _) (by preserve)
  obtain ⟨_,_,test,h3⟩ := h2.split (raw_t _) (by preserve)
  obtain ⟨_,_,edge,h4⟩ := h3.split (jcc_t _ _) (by preserve)
  obtain ⟨rfl,rfl⟩ := h4.pure
  exact ⟨eq,room,_,_,load,test,edge⟩

theorem Pending.br_if (h : Pending v m d ls base s (.br_if n::prog) a out b) :
    ∃ dst t done cond taken to next,
      ls[n]? = some dst ∧ Seen v fresh a done cond ∧
      Seen v (exitIfZero v.frame base s done) cond t taken ∧
      Seen v (branch v.frame base t dst) taken () to ∧ Seen v (mark done) to () next ∧
      Pending v m d ls base t prog next out b := by
  obtain ⟨r,rules,seen⟩ := h
  rcases rules.br_if n s with ⟨dst,hit,eq⟩ | ⟨e,err⟩
  · obtain ⟨_,_,act,tail⟩ := rules.head seen
    rw [eq] at act
    obtain ⟨done,_,get,act⟩ := act.split fresh_t (by preserve)
    obtain ⟨_,_,test,act⟩ := act.split (exit_t _ _ _ _) (by preserve)
    obtain ⟨_,_,jump,act⟩ := act.split (branch_t _ _ _ _) (by preserve)
    obtain ⟨_,_,mark,act⟩ := act.split (mark_t _) (by preserve)
    exact ⟨dst,_,done,_,_,_,_,hit,get,test,jump,mark,rules.nextPart act tail⟩
  · exact False.elim (seen.progress e err)

#print axioms Seen.exitIfZero
#print axioms Pending.br_if

end LeanExe.X86.Native.Interval
