module

public import DirectX86.SseFlags

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def choose (wide : Bool) (p : Cond) (g : Gpr) : Instr :=
  .move (.cmovcc p (lane wide) (.inPlace .rax) (.reg (.low g)))

def select (wide : Bool) (p : Cond) (g : Gpr) (a : IntRegs) :=
  ((a.gpr.get (if p.holds a.flags then g else .rax)).zext (width wide)).zext 64

theorem keepA (a : IntRegs) (w : U64) : Still a (a.set .rax w) := by
  apply Still.of_keeps
  intro g ne _
  simp [IntRegs.set,Table.get_set,ne]

theorem cmov (wide : Bool) (p : Cond) (g : Gpr) :
    Evaluates (choose wide p g) a f fun b u => b = a.set .rax (select wide p g a) ∧ u = f := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  let b := (intRegs r.user).set .rax (select wide p g (intRegs r.user))
  have done := keepA (intRegs r.user) (select wide p g (intRegs r.user))
  cases wide <;>
    change s.Runs (do
      let taken := p.holds (← Sem.regs).flags
      let skip ← if taken then pure false else Sem.shows .cmovSkipsLoad
      let old ← readGpr _ .rax
      let new ← if skip then pure old else readGpr _ g
      writeGpr _ .rax (if taken then new else old)) r x _
  all_goals
    refine .bind (.done rfl ?_)
    cases taken : p.holds r.flags <;> simp only [Bool.false_eq_true,↓reduceIte]
    · refine ⟨trivial,fun skip _ => ?_⟩
      cases skip <;> refine ⟨rfl,b,simd r.user,?_,done,rfl,rfl,std,rfl,rfl⟩ <;>
        simp only [b,select,intRegs,taken,Bool.false_eq_true,↓reduceIte] <;> rfl
    · refine .done (a := ()) (r' := update r b (simd r.user)) ?_
        ⟨rfl,b,simd r.user,rfl,done,rfl,rfl,std,rfl,rfl⟩
      simp only [b,select,intRegs,taken,↓reduceIte]
      rfl

def literal (word : UInt64) : Instr :=
  .move (.mov .b64 (.reg (.low .rcx) (.imm word.toBitVec)))

theorem setC (w : UInt64) :
    Evaluates (literal w) a f fun b u => b = a.set .rcx w.toBitVec ∧ u = f := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine .done rfl ⟨rfl,(intRegs r.user).set .rcx w.toBitVec,simd r.user,
    rfl,Still.of_keeps ?_,rfl,rfl,std,rfl,rfl⟩
  intro g _ ne
  simp [IntRegs.set,Table.get_set,ne]

def bitMask : Instr :=
  .arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rax) (.imm 1))) .set)

def bit (x : U64) := ((x.zext 32) &&& 1#32).zext 64

theorem mask :
    Evaluates bitMask a f fun b u => b.gpr.get .rax = bit (a.gpr.get .rax) ∧ u = f := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  let b := (intRegs r.user).set .rax (bit (r.gpr.get .rax))
  have complete (r' : Regs)
      (all : r' = update r { b with flags := r'.flags } (simd r.user))
      (df : r'.flags.df = r.flags.df) :
      ∃ d u, r' = update r d u ∧ Still (intRegs r.user) d ∧ d.rip = r.rip ∧
        d.flags.df = r.flags.df ∧ u.standard ∧
        d.gpr.get .rax = bit (r.gpr.get .rax) ∧ u = simd r.user :=
    ⟨{ b with flags := r'.flags },simd r.user,all,keepA _ _,rfl,df,std,Table.get_set_self ..,rfl⟩
  refine ⟨trivial,fun free _ => ?_⟩
  cases free
  · exact ⟨rfl,complete _ rfl rfl⟩
  · exact ⟨trivial,fun _ _ => ⟨rfl,complete _ rfl rfl⟩⟩

#print axioms cmov
#print axioms mask

end LeanExe.X86.Execution.SSE
