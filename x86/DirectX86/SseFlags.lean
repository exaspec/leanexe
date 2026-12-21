module

public import DirectX86.SseEncoding

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

abbrev Value (wide : Bool) := Bits (width wide)

def decode (wide : Bool) (x : Value wide) := Ieee.unpack (format wide) Mxcsr.initial x

theorem unpack (std : f.standard) (wide : Bool) (x : Value wide) :
    Ieee.unpack (format wide) f.mxcsr x = decode wide x := by
  rw [normalized std]
  rfl

def order (wide : Bool) (x y : Value wide) := Ieee.compare (decode wide x) (decode wide y)

def compareFlags (t : FloatFormat) (m : Mxcsr) (x y : Bits t.width) : Sem FloatOrder := do
  let l := Ieee.unpack t m x
  let h := Ieee.unpack t m y
  raiseSimdExceptions (CompareKind.quiet.raises t l h) .mxcsr
  pure (Ieee.compare l h)

theorem flagsSem (wide : Bool) (v : VReg) (s : WpEnv) (r : Regs) :
    (ucomi wide v).exec s.env r =
      (do let res ← compareFlags (format wide) (simd r.user).mxcsr (low (simd r.user) wide 0)
            (low (simd r.user) wide v)
          Sem.setFlags res.flags) s.env r := by
  cases wide <;> rfl

theorem flags (wide : Bool) (v : VReg) :
    Evaluates (ucomi wide v) a f fun b u =>
      b.gpr = a.gpr ∧ u.vec = f.vec ∧
      b.flags = (order wide (low f wide 0) (low f wide v)).flags a.flags := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch (by cases wide <;> rfl) ok (equivalent (flagsSem wide v s r) ?_)
  unfold compareFlags
  dsimp only
  rw [unpack std,unpack std]
  let l := decode wide (low (simd r.user) wide 0)
  let h := decode wide (low (simd r.user) wide v)
  let exc := CompareKind.quiet.raises (format wide) l h
  let result := (Ieee.compare l h).flags r.flags
  refine .bind (.bind (exceptions _ std (.done rfl (.done rfl ?_))))
  exact ⟨rfl,{intRegs r.user with flags := result},⟨r.vec,r.mxcsr.flagging exc⟩,rfl,
    .refl,rfl,rfl,std,rfl,rfl,rfl⟩

#print axioms flags

end LeanExe.X86.Execution.SSE
