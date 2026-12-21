module

public import DirectX86.SseExec

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def format (wide : Bool) := if wide then Ieee.double else Ieee.single

abbrev width (wide : Bool) : Nat := (format wide).width

def lane (wide : Bool) : Size16Up := if wide then .b64 else .b32

def load (wide : Bool) (v : VReg) (g : Gpr) : Instr :=
  .simdMove (.movFromInt .legacy (lane wide) v (.reg g))

def save (wide : Bool) : Instr :=
  .simdMove (.movToInt .legacy (lane wide) (.reg .rax) 0)

theorem input (wide : Bool) : Encoded (FP.input wide) (load wide 0 .rax) := by
  cases wide <;> decide +kernel

theorem second (wide : Bool) : Encoded (FP.second wide) (load wide 1 .rcx) := by
  cases wide <;> decide +kernel

theorem outputBits (wide : Bool) : Encoded (FP.outputBits wide) (save wide) := by
  cases wide <;> decide +kernel

def low (f : SIMD) (wide : Bool) (v : VReg) : Bits (width wide) :=
  (f.vec.get v).zext (width wide)

theorem splice_low {k m n : Nat} (x : Bits n) (y : Bits m) (h : k ≤ n) (d : k ≤ m) :
    (x.splice 0 y).zext k = y.zext k := by
  ext i hi
  have im := Nat.lt_of_lt_of_le hi d
  have hn := Nat.lt_of_lt_of_le hi h
  simp [Bits.splice,Bits.zext,Bits.slice,im,hn]

theorem lower {k m n : Nat} (x : Bits n) (h : k ≤ m) :
    (x.zext m).zext k = x.zext k := by
  ext i hi
  simp [Bits.zext,Nat.lt_of_lt_of_le hi h]

theorem write (xmm : VReg) (bits : Bits 128)
    (k : ∀ out : Bits 512, out.zext 128 = bits →
      Q () {r with vec := r.vec.set xmm out} x) :
    s.Runs (writeVec .legacy xmm bits) r x Q := by
  let n := if r.xcr0.zmmHi256 then 512 else 256
  let prev := r.vec.get xmm
  let new := prev.splice 0 (((prev.zext 512).splice 0 bits).zext n)
  refine .done (a := ()) (r' := {r with vec := r.vec.set xmm new}) rfl (k _ ?_)
  have enough : 128 ≤ n := by unfold n; split <;> decide
  unfold new
  rw [splice_low _ _ (by decide) enough,lower _ enough,
    splice_low _ _ (by decide) (by decide)]
  exact BitVec.setWidth_eq _

theorem toInt (wide : Bool) :
    Evaluates (save wide) a f (fun b u =>
      b = a.set .rax ((low f wide 0).zext 64) ∧ u = f) := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch (by cases wide <;> rfl) ok ?_
  let b := (intRegs r.user).set .rax ((low (simd r.user) wide 0).zext 64)
  refine .done (a := ()) (r' := update r b (simd r.user)) ?_ ⟨rfl,b,simd r.user,rfl,?_,rfl,rfl,std,rfl,rfl⟩
  · cases wide <;> rfl
  · apply Still.of_keeps
    intro g ne _
    simp [b,IntRegs.set,Table.get_set,ne]

theorem equivalent {m n : Sem Unit} (same : m s.env r = n s.env r)
    (run : s.Runs n r x Q) : s.Runs m r x Q := by
  unfold WpEnv.Runs
  rw [same]
  exact run

theorem fromInt (wide : Bool) (v : VReg) (g : Gpr) :
    Evaluates (load wide v g) a f (fun b u =>
      b = a ∧ low u wide v = (a.gpr.get g).zext (width wide) ∧
        ∀ j, j ≠ v → u.vec.get j = f.vec.get j) := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch (by cases wide <;> rfl) ok ?_
  let bits := ((r.gpr.get g).zext (width wide)).zext 128
  have run : (load wide v g).exec s.env r = writeVec .legacy v bits s.env r := by
    cases wide <;> rfl
  refine equivalent run ?_
  refine write _ _ fun out eq =>
    ⟨rfl,intRegs r.user,⟨r.vec.set v out,r.mxcsr⟩,rfl,.refl,rfl,rfl,std,rfl,?_,?_⟩
  · have le : width wide ≤ 128 := by cases wide <;> decide
    simp only [low,Table.get_set_self]
    rw [← lower out le,eq,lower _ le]
    exact BitVec.setWidth_eq _
  · intro j ne
    simp [Table.get_set,ne]
    rfl

#print axioms toInt
#print axioms fromInt

end LeanExe.X86.Execution.SSE
