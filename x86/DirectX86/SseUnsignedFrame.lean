module

public import DirectX86.SseZero
public import DirectX86.SseRestore
public import DirectX86.SseHalfFrame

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

def SSE.zeroBytes (w : Bool) :=
  FP.input w ++ [0x66,0x0f,0xef,0xc9] ++ FP.ucomi w 0xc1

theorem InFrame.compareZero (here : InFrame F st ws p y)
    (code : Slice im p (zeroBytes wide)) :
    let operand := (y.a.gpr.get .rax).zext (width wide)
    Quiet X y fun z => InFrame F st ws (p+(zeroBytes wide).length) z ∧
      low z.f wide 0 = operand ∧
      (Cond.belowOrEqual.holds z.a.flags = true ↔ nan operand = true ∨ scaled operand ≤ 0) := by
  unfold zeroBytes at *
  obtain ⟨start,cmp⟩ := code.split
  obtain ⟨input,clear⟩ := start.split
  simp only [List.length_append,← Nat.add_assoc] at cmp ⊢
  refine (here.vectorOp input (SSE.input _) (fromInt _ _ _)).thenDo ?_
  rintro a ⟨r,_,eq,_⟩
  refine (r.vectorOp clear clearBytes (clear_run wide)).thenDo ?_
  rintro b ⟨r',_,hold,zero⟩
  refine (r'.vectorOp cmp (ucomiOther _) (SSE.flags _ _)).mono ?_
  rintro z ⟨q,_,vec,flags⟩
  refine ⟨q,?_,?_⟩
  · unfold low
    rw [vec]
    exact hold.trans eq
  · rw [flags,hold,zero,eq]
    exact flags_zero _ _

theorem InFrame.reduceHigh (here : InFrame F st ws p y)
    (code : Slice im p [FP.scalarPrefix wide,0x0f,0x5c,0xc1]) :
    Quiet X y fun z => InFrame F st ws (p+4) z ∧ low z.f wide 0 =
      computed .sub (low y.f wide 0) (low y.f wide 1) := by
  refine (here.vectorOp code (Calculation.sub.encoded _) (SSE.binary wide .sub 1).run).mono ?_
  rintro z ⟨r,_,eq⟩
  erw [eq,arithmeticValue wide .sub _ here.1.fp]
  exact ⟨r,rfl⟩

theorem InFrame.restoreHigh (here : InFrame F st ws p y)
    (code : Slice im p (cvttBytes wide ++ [0x48,0x0f,0xba,0xe8,63])) :
    Quiet X y fun z =>
      InFrame F st ws (p+(cvttBytes wide ++ [0x48,0x0f,0xba,0xe8,63]).length) z ∧
      z.a.gpr.get .rax = ((SSE.toSigned wide true (low y.f wide 0)).zext 64).setBit 63 true := by
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨trunc,set⟩ := code.split
  refine (here.truncate trunc (cvtt64 _)).thenDo ?_
  rintro u ⟨r,eq,_⟩
  refine (r.setReg set ?_ (Typed.bit63DF true) (by decide)).mono ?_
  · decide +kernel
  rintro z ⟨h,b,_⟩
  exact ⟨h,by rw [b,Table.get_set_self,eq]⟩

theorem InFrame.toMax (here : InFrame F st ws p y)
    (code : Slice im p [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff]) :
    Quiet X y fun z => InFrame F st ws (p+7) z ∧ z.a.gpr.get .rax = maxWord.toBitVec := by
  refine (here.setReg code ?_ (SetsKeepingDF.movImm (g := .rax) (v := maxWord.toBitVec))
    (by decide)).mono ?_
  · decide +kernel
  rintro z ⟨r,b,_⟩
  exact ⟨r,by rw [b,Table.get_set_self]⟩

theorem InFrame.toZero (here : InFrame F st ws p y) (code : Slice im p [0x31,0xc0]) :
    Quiet X y fun z => InFrame F st ws (p+2) z ∧ z.a.gpr.get .rax = 0#64 := by
  refine (here.setReg code ?_ (GPR.xor32 .rax) (by decide)).mono ?_
  · decide +kernel
  rintro z ⟨r,b,_⟩
  exact ⟨r,by rw [b,Table.get_set_self]; rfl⟩

#print axioms InFrame.compareZero
#print axioms InFrame.restoreHigh
#print axioms InFrame.toMax

end LeanExe.X86.Execution
