module

public import DirectX86.NestRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}
variable {d base : Nat} {ls : List Target} {s t : Stack} {prog : Program}
    {out : Option Stack} {op : Instruction}
variable {r : Scan} {x : Build Stack} {y : Build Unit}

open Stays

variable {pa ra : Nat} {ps rs : Stack} {yes no : Program}

theorem Pending.iff (h : Pending v m d ls base s (.iff pa ra yes no ps rs::prog) a out b) :
    pa = 0 ∧ ps = [] ∧ ra = rs.length ∧ ra ≤ 1 ∧
    ∃ alt done altPos test t pos₁ jumpPos label pos₂ endPos next,
      Seen v fresh a alt altPos ∧ Seen v fresh altPos done test ∧
      Seen v (exitIfZero v.frame base s alt) test t pos₁ ∧
      Checked v m d (⟨done,t.length,rs.reverse⟩::ls) t yes (rs.reverse ++ t) pos₁ jumpPos ∧
      Seen v (jump done) jumpPos () label ∧ Seen v (mark alt) label () pos₂ ∧
      Checked v m d (⟨done,t.length,rs.reverse⟩::ls) t no (rs.reverse ++ t) pos₂ endPos ∧
      Seen v (mark done) endPos () next ∧
      Pending v m d ls base (rs.reverse ++ t) prog next out b := by
  obtain ⟨r,rules,seen⟩ := h
  obtain ⟨_,_,step,rest⟩ := rules.head seen
  rw [rules.iff] at step
  obtain ⟨_,_,ok,e₁⟩ := step.split (block_t _ _ _ _) (by preserve)
  obtain ⟨pa0,empty,arity,limit,rfl⟩ := ok.block
  obtain ⟨alt,_,get₁,e₂⟩ := e₁.split fresh_t (by preserve)
  obtain ⟨done,_,get₂,e₃⟩ := e₂.split fresh_t (by preserve)
  obtain ⟨t,_,exit,e₄⟩ := e₃.split (exit_t _ _ _ _) (by preserve)
  obtain ⟨_,_,one,e₅⟩ := e₄.split (sequence_t _ _ _ _ _ _) (by preserve)
  obtain ⟨_,_,valid₁,e₆⟩ := e₅.split (end_t _ _) (by preserve)
  obtain ⟨rfl,ok₁⟩ := end_info valid₁.run
  obtain ⟨_,_,jump,e₇⟩ := e₆.split (jump_t _) (by preserve)
  obtain ⟨_,_,mark₁,e₈⟩ := e₇.split (mark_t _) (by preserve)
  obtain ⟨_,_,two,e₉⟩ := e₈.split (sequence_t _ _ _ _ _ _) (by preserve)
  obtain ⟨_,_,valid₂,e₁₀⟩ := e₉.split (end_t _ _) (by preserve)
  obtain ⟨rfl,ok₂⟩ := end_info valid₂.run
  obtain ⟨_,_,mark₂,endStep⟩ := e₁₀.split (mark_t _) (by preserve)
  exact ⟨pa0, empty, arity, limit, alt, done, _, _, t, _, _, _, _, _, _,
    get₁, get₂, exit, ⟨_,one,ok₁⟩, jump, mark₁, ⟨_,two,ok₂⟩, mark₂, rules.nextPart endStep rest⟩

#print axioms Pending.iff

end LeanExe.X86.Native.Interval
