module

public import DirectX86.ChoiceRange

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

def Checked (v : View) (m : Module) (d : Nat) (ls : List Target)
    (s : Stack) (prog : Program) (expected : Stack) (a b : Builder) : Prop :=
  ∃ endStack, Seen v (sequence m v.frame d ls s prog) a endStack b ∧
    ∀ t, endStack = some t → t = expected

theorem Checked.pending (h : Checked v m d ls s prog t a b) :
    ∃ k endStack, d = k+1 ∧ Pending v m k ls s.length s prog a endStack b ∧
      (∀ u, endStack = some u → u = t) := by
  obtain ⟨endStack,seen,valid⟩ := h
  obtain ⟨k,eq,run⟩ := seen.depth
  exact ⟨k,endStack,eq,run,valid⟩

variable {pa ra : Nat} {ps rs : Stack} {code yes no : Program}

theorem Pending.block (h : Pending v m d ls base s (.block pa ra code ps rs::prog) a out b) :
    pa = 0 ∧ ps = [] ∧ ra = rs.length ∧ ra ≤ 1 ∧
    ∃ l first last next, Seen v fresh a l first ∧
      Checked v m d (⟨l,s.length,rs.reverse⟩::ls) s code (rs.reverse ++ s) first last ∧
      Seen v (mark l) last () next ∧ Pending v m d ls base (rs.reverse ++ s) prog next out b := by
  obtain ⟨r,rules,seen⟩ := h
  obtain ⟨_,_,step,rest⟩ := rules.head seen
  rw [rules.block] at step
  obtain ⟨_,_,ok,e₁⟩ := step.split (block_t _ _ _ _) (by preserve)
  obtain ⟨pa0,empty,arity,limit,rfl⟩ := ok.block
  obtain ⟨l,first,get,e₂⟩ := e₁.split fresh_t (by preserve)
  obtain ⟨stack,last,seq,e₃⟩ := e₂.split (sequence_t _ _ _ _ _ _) (by preserve)
  obtain ⟨_,next,mark,e₄⟩ := e₃.split (mark_t _) (by preserve)
  obtain ⟨_,_,valid,endStep⟩ := e₄.split (end_t _ _) (by preserve)
  obtain ⟨rfl,checked⟩ := end_info valid.run
  exact ⟨pa0, empty, arity, limit, l, first, last, _, get, ⟨stack,seq,checked⟩, mark,
    rules.nextPart endStep rest⟩

theorem Pending.loop (h : Pending v m d ls base s (.loop pa ra code ps rs::prog) a out b) :
    pa = 0 ∧ ps = [] ∧ ra = rs.length ∧ ra ≤ 1 ∧
    ∃ l label first last, Seen v fresh a l label ∧ Seen v (mark l) label () first ∧
      Checked v m d (⟨l,s.length,[]⟩::ls) s code (rs.reverse ++ s) first last ∧
      Pending v m d ls base (rs.reverse ++ s) prog last out b := by
  obtain ⟨r,rules,seen⟩ := h
  obtain ⟨_,_,step,rest⟩ := rules.head seen
  rw [rules.loop] at step
  obtain ⟨_,_,ok,e₁⟩ := step.split (block_t _ _ _ _) (by preserve)
  obtain ⟨pa0,empty,arity,limit,rfl⟩ := ok.block
  obtain ⟨l,label,get,e₂⟩ := e₁.split fresh_t (by preserve)
  obtain ⟨_,first,mark,e₃⟩ := e₂.split (mark_t _) (by preserve)
  obtain ⟨stack,last,seq,e₄⟩ := e₃.split (sequence_t _ _ _ _ _ _) (by preserve)
  obtain ⟨_,_,valid,endStep⟩ := e₄.split (end_t _ _) (by preserve)
  obtain ⟨rfl,checked⟩ := end_info valid.run
  exact ⟨pa0, empty, arity, limit, l, label, first, _, get, mark, ⟨stack,seq,checked⟩,
    rules.nextPart endStep rest⟩

#print axioms Pending.block
#print axioms Pending.loop

end LeanExe.X86.Native.Interval
