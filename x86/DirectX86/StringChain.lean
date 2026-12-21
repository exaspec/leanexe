module

public import DirectX86.StringCycle

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {i n : Nat} {v q : U64}
variable {fromPtr : Option U64} {vals ws : Words} {ys : List (DataMove 64)}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte}
variable {len : Nat}
open Execution
variable {z t : Machine} {a : IntRegs} {ip : U64}

def Complete (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals ws : Words) (z : Machine) (ip : U64) (t : Machine) :=
  t.a.rip = ip ∧ t.a.gpr = afterGpr z.a.gpr fromPtr q count count ∧
  t.a.flags = z.a.flags ∧ t.f = z.f ∧ Outside X q count z.v t.v ∧
    Area X base code fromPtr q count vals (Copy.placed ws vals count) t.v

theorem chain {α : Type} {host : Request α → Machine → (Machine → Prop) → Prop}
    {off : Nat}
    (enc : Encoded code off len (.string (ins fromPtr)))
    (rip : z.a.rip = pc base off)
    (area : Area X base code fromPtr q count vals ws z.v)
    (start : Setup z.a fromPtr q count vals) (pos : 0 < count) :
    Execution.Runs X host (Complete X base code fromPtr q count vals ws z (pc base (off+len))) [] z := by
  induction count using Nat.strong_induction_on generalizing fromPtr q vals ws z with
  | ind n ih =>
    refine .compute (instruction enc rip area start pos) ?_
    rintro t ⟨i,gt,le,atPC,regs,flags,fp,out,_,words⟩
    by_cases all : i = n
    · subst i
      rw [ite_eq_left rfl] at atPC
      exact .done ⟨atPC,regs,flags,fp,out,words.complete⟩
    have lt : i < n := by omega
    rw [ite_eq_right all,rip] at atPC
    have code' : Encoded code off len (.string (ins (shiftPtr fromPtr i))) := by
      rw [operation_same]
      exact enc
    have tail := ih (n-i) (by omega) code' atPC (words.suffix lt) (start.shift regs flags) (by omega)
    refine tail.bind (ys := []) ?_
    rintro u ⟨atNext,gs,fs,xmm,outside,done⟩
    obtain ⟨extend,_,full⟩ := words.extend lt done outside
    rw [regs,afterGpr_twice,Nat.add_sub_of_le le] at gs
    rw [Nat.add_sub_of_le le] at full
    exact .done ⟨atNext,gs,fs.trans flags,xmm.trans fp,out.trans extend,full.complete⟩

#print axioms chain

end LeanExe.X86.Memory.String
