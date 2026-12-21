module

public import DirectX86.SseLimits

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {z : Machine} {value : UInt64} {view : View} {first last : Builder}

open SSE Sim _root_.X86.Insn

variable {wide : Bool} {insn : Instr} {bytes : List UInt8} {op : ScalarOp wide}

def SSE.chooseBytes : List UInt8 := [0x0f,0x43,0xc1] ++ [0x0f,0x4a,0xc2]

theorem SSE.pick (a : IntRegs) (x : Value false) (f : Flags)
    (flags : a.flags = (order false x (point false 0x4f000000)).flags f)
    (trunc : a.gpr.get .rax = (SSE.toSigned false false x).zext 64)
    (max : a.gpr.get .rcx = 0x7fffffff#64)
    (zero : a.gpr.get .rdx = 0#64) :
    SSE.select false .parityEven .rdx (a.set .rax (SSE.select false .aboveOrEqual .rcx a)) =
      Bits.zext 64 (clamp x) := by
  have reduce (v : Value false) : (v.zext 64).zext (width false) = v := by
    rw [lower _ (by decide)]
    exact BitVec.setWidth_eq _
  simp only [SSE.select,IntRegs.set,flags,flags_nan x limit31 f,flags_above x limit31 f,
    clamp]
  cases nan x <;> by_cases high : (threshold false 31 : Int) ≤ scaled x <;>
    simp [Table.get_set,high,trunc,max,zero,reduce]
  all_goals rfl

theorem InFrame.selectSigned {operand : Value false} {f : Flags}
    (here : InFrame F st ws p y) (code : Slice im p chooseBytes)
    (flags : y.a.flags = (order false operand (point false 0x4f000000)).flags f)
    (trunc : y.a.gpr.get .rax = (SSE.toSigned false false operand).zext 64)
    (max : y.a.gpr.get .rcx = 0x7fffffff#64)
    (zero : y.a.gpr.get .rdx = 0#64) :
    Quiet X y fun z => InFrame F st ws (p+chooseBytes.length) z ∧
      z.a.gpr.get .rax = Bits.zext 64 (clamp operand) := by
  unfold chooseBytes at *
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨a,b⟩ := code.split
  refine (here.vectorOp a ?_ (cmov false .aboveOrEqual .rcx)).thenDo ?_
  · decide +kernel
  rintro u ⟨r,eq,_⟩
  refine (r.vectorOp b ?_ (cmov false .parityEven .rdx)).mono ?_
  · decide +kernel
  rintro z ⟨r',after,_⟩
  refine ⟨r',?_⟩
  rw [after,eq]
  simp only [IntRegs.set,Table.get_set_self]
  exact pick _ _ _ flags trunc max zero

#print axioms InFrame.selectSigned

end LeanExe.X86.Execution
