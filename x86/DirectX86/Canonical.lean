module

public import DirectX86.SseInputs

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

def SSE.nanWord (wide : Bool) : UInt64 := if wide then 0x7ff8000000000000 else 0x7fc00000

def SSE.canonical (wide : Bool) (x : Value wide) : U64 :=
  if Ieee.isNan (SSE.decode wide x) then (nanWord wide).toBitVec else x.zext 64

theorem SSE.unordered (x y : FloatValue) :
    (Ieee.compare x y == .unordered) = (Ieee.isNan x || Ieee.isNan y) := by
  unfold Ieee.compare
  split
  · rename_i eq
    rw [eq]
    rfl
  · rename_i eq
    rw [Bool.eq_false_iff.mpr eq]
    split <;> repeat' first | rfl | split

theorem SSE.parity (wide : Bool) (x : Value wide) (f : Flags) :
    ((order wide x x).flags f).pf = Ieee.isNan (SSE.decode wide x) := by
  simp only [FloatOrder.flags,order,unordered,Bool.or_self]

theorem SSE.nanLiteral (wide : Bool) :
    SSE.Encoded (FP.literalC (nanWord wide)) (SSE.literal (nanWord wide)) := by
  cases wide <;> decide +kernel

theorem SSE.ifUnordered :
    SSE.Encoded [0x48,0x0f,0x4a,0xc1] (choose true .parityEven .rcx) := by
  decide +kernel

theorem InFrame.canonical (here : InFrame F st ws p y)
    (code : Slice im p (FP.canonical wide)) :
    Quiet X y fun z => InFrame F st ws (p + (FP.canonical wide).length) z ∧
      z.a.gpr.get .rax = SSE.canonical wide (low y.f wide 0) := by
  unfold FP.canonical at code ⊢
  simp only [List.length_append,← Nat.add_assoc]
  obtain ⟨head,move⟩ := code.split
  obtain ⟨start,set⟩ := head.split
  obtain ⟨test,read⟩ := start.split
  simp only [List.length_append,← Nat.add_assoc] at set move
  refine (here.vectorOp test (ucomiSelf _) (SSE.flags _ _)).thenDo ?_
  rintro mid ⟨r,_,regs,flags⟩
  refine (r.vectorOp read (outputBits _) (SSE.toInt _)).thenDo ?_
  rintro next ⟨u,saved,_⟩
  refine (u.vectorOp set (nanLiteral wide) (setC _)).thenDo ?_
  rintro last ⟨v,loaded,_⟩
  refine (v.vectorOp move ifUnordered (cmov _ _ _)).mono ?_
  rintro z ⟨rz,moved,_⟩
  refine ⟨rz,?_⟩
  rw [moved]
  simp only [IntRegs.set,Table.get_set_self,SSE.select,loaded,saved,flags,
    Cond.holds,parity]
  unfold low
  rw [regs]
  unfold SSE.canonical
  generalize Ieee.isNan _ = pred
  cases pred <;> simp [Table.get_set,Bits.zext,show width true = 64 from rfl]

#print axioms InFrame.canonical

end LeanExe.X86.Execution
