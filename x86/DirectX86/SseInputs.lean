module

public import DirectX86.SseStep
public import DirectX86.SseGpr
public import DirectX86.GlobalRule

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

theorem InFrame.inputs (here : InFrame F st ws p y)
    (code : Slice im p (FP.input wide ++ FP.second wide)) :
    Quiet X y fun z => InFrame F st ws (p + (FP.input wide ++ FP.second wide).length) z ∧
      low z.f wide 0 = (y.a.gpr.get .rax).zext (width wide) ∧
      low z.f wide 1 = (y.a.gpr.get .rcx).zext (width wide) := by
  simp only [List.length_append,← Nat.add_assoc]
  obtain ⟨first,second⟩ := code.split
  refine (here.vectorOp first (SSE.input _) (fromInt _ _ _)).thenDo ?_
  rintro mid ⟨r,eq,xmm0,_⟩
  refine (r.vectorOp second (SSE.second _) (fromInt _ _ _)).mono ?_
  rintro z ⟨r',_,xmm1,keep⟩
  refine ⟨r',?_,?_⟩
  · unfold low
    rw [keep 0 (by decide)]
    exact xmm0
  · rw [eq] at xmm1
    exact xmm1

def SSE.Answer (wide : Bool) := Value wide → Value wide → Value wide

def SSE.Agrees (op : ScalarOp wide) (answer : Answer wide) :=
  ∀ (f : SIMD), f.standard → ∀ x y, (op f.mxcsr x y).value = answer x y

theorem InFrame.binaryOp {answer : Answer wide} (here : InFrame F st ws p y)
    (code : Slice im p (FP.input wide ++ FP.second wide ++ bytes))
    (enc : SSE.Encoded bytes insn) (act : Lane wide insn 1 op)
    (ok : Agrees op answer) :
    Quiet X y fun z => InFrame F st ws (p + (FP.input wide ++ FP.second wide ++ bytes).length) z ∧
      low z.f wide 0 = answer ((y.a.gpr.get .rax).zext (width wide))
        ((y.a.gpr.get .rcx).zext (width wide)) := by
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨pair,body⟩ := code.split
  refine (here.inputs pair).thenDo ?_
  rintro mid ⟨r,xmm0,xmm1⟩
  refine (r.vectorOp body enc act.run).mono ?_
  rintro z ⟨r',_,result⟩
  exact ⟨r',by rw [result,ok _ r.1.fp,xmm0,xmm1]⟩

theorem InFrame.unaryOp {answer : Value wide → Value wide} (here : InFrame F st ws p y)
    (code : Slice im p (FP.input wide ++ bytes))
    (enc : SSE.Encoded bytes insn) (act : Lane wide insn 0 op)
    (ok : ∀ (f : SIMD), f.standard → ∀ x, (op f.mxcsr x x).value = answer x) :
    Quiet X y fun z => InFrame F st ws (p + (FP.input wide ++ bytes).length) z ∧
      low z.f wide 0 = answer ((y.a.gpr.get .rax).zext (width wide)) := by
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨first,body⟩ := code.split
  refine (here.vectorOp first (SSE.input _) (fromInt _ _ _)).thenDo ?_
  rintro mid ⟨r,_,xmm0,_⟩
  refine (r.vectorOp body enc act.run).mono ?_
  rintro z ⟨r',_,result⟩
  exact ⟨r',by rw [result,ok _ r.1.fp,xmm0]⟩

#print axioms InFrame.binaryOp
#print axioms InFrame.unaryOp

end LeanExe.X86.Execution
