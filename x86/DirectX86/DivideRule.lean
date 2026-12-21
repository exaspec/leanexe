module

public import DirectX86.ScalarRule
public import DirectX86.FrameDivide
public import DirectX86.QuietAfter

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {action : Build Unit} {scalarOp : Scalar} {src dst : ValueType}
    {left word : UInt64} {right output : Option UInt64} {w : UInt64} {first last : Builder}

open Interval.Stays _root_.X86.Insn

theorem Calculates.division (rem : Bool) (a d : UInt64) :
    Calculates c (divide c.view.frame.division rem).emit a (some d)
      (if d = 0 then none else some (if rem then a%d else a/d)) := by
  rintro start stop st ws y seen ⟨here,rax,rcx⟩
  simp only [divide] at seen
  obtain ⟨_,_,test,more⟩ := seen.split (raw_t _) (by preserve)
  obtain ⟨_,_,jump,more⟩ := more.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,run,move⟩ := more.split (raw_t _) (by preserve)
  obtain ⟨target,_,mark,_⟩ := c.exits.divide
  apply Quiet.after (here.testC test rfl)
  rintro r v ⟨atJump,regs,zf⟩
  apply Quiet.after (atJump.jcc .equal jump rfl mark)
  rintro b w ⟨after,regs',_⟩
  have zero : Cond.equal.holds r.flags = true ↔ d = 0 := by
    change r.flags.zf = true ↔ _
    rw [zf,rcx _ rfl,beq_iff_eq]
    exact UInt64.toBitVec_inj
  rcases Classical.em (d = 0) with bad | bad
  · rw [ite_eq_left (zero.mpr bad)] at after
    rw [ite_eq_left bad]
    apply Quiet.reaches (after.divide c.exits rfl mark)
    exact fun _ _ hit => hit
  · rw [ite_eq_right (mt zero.mp bad)] at after
    rw [ite_eq_right bad]
    have same := regs'.trans regs
    have result := after.quotient run rfl a d bad
      ((congrArg (fun g : Table Gpr U64 => g.get .rax) same).trans rax)
      ((congrArg (fun g : Table Gpr U64 => g.get .rcx) same).trans (rcx _ rfl))
    cases rem
    · simp only [Bool.false_eq_true,↓reduceIte] at move ⊢
      obtain ⟨_,rfl⟩ := move.pure
      apply Quiet.reaches result
      exact fun _ _ hit => ⟨hit.1,hit.2.1⟩
    · simp only [↓reduceIte] at move ⊢
      apply Quiet.after result
      rintro _ _ ⟨atMove,_,rdx⟩
      apply Quiet.reaches (atMove.remainder move rfl)
      exact fun _ _ hit => ⟨hit.1,hit.2.trans rdx⟩

theorem Handles.division (rem : Bool) : Handles c (if rem then .remUI64 else .divUI64) := by
  refine Handles.binary (divide c.view.frame.division rem)
    (by cases rem <;> intro _ _ <;> rfl) rfl (divide_t _ _) ?_
  intro st ps ls vs v u left right
  obtain ⟨a,rfl⟩ := Fuel.type_i64 left
  obtain ⟨d,rfl⟩ := Fuel.type_i64 right
  have run := Calculates.division (c := c) rem a d
  by_cases bad : d = 0
  · subst d
    rw [ite_eq_left rfl] at run
    refine .zero ?_ run
    cases rem
    · exact fun _ _ _ => .divUI64Zero
    · exact fun _ _ _ => .remUI64Zero
  · rw [ite_eq_right bad] at run
    refine .ok (val := .i64 (if rem then a%d else a/d)) ?_ (.i64 _) run
    cases rem
    · exact fun _ _ _ => .divUI64 bad
    · exact fun _ _ _ => .remUI64 bad

#print axioms Calculates.division
#print axioms Handles.division

end LeanExe.X86.Execution.Sim
