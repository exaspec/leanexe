module

public import DirectX86.FrameRegister
public import DirectX86.SseSaturate
public import DirectX86.SseConvertFrame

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

theorem InFrame.loadFloat (here : InFrame F st ws p y)
    (code : Slice im p (FP.literalC value ++ FP.second wide))
    (enc : SSE.Encoded (FP.literalC value) (literal value)) :
    Quiet X y fun z =>
      InFrame F st ws (p+(FP.literalC value ++ FP.second wide).length) z ∧
      z.a.gpr.get .rax = y.a.gpr.get .rax ∧ low z.f wide 0 = low y.f wide 0 ∧
      low z.f wide 1 = point wide value := by
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨left,right⟩ := code.split
  refine (here.vectorOp left enc (setC _)).thenDo ?_
  rintro u ⟨r,regs,fp⟩
  refine (r.vectorOp right (second _) (fromInt _ _ _)).mono ?_
  rintro z ⟨r',after,eq,keep⟩
  refine ⟨r',?_,?_,?_⟩
  · simp [after,regs,IntRegs.set,Table.get_set]
  · unfold low
    rw [keep _ (by decide),fp]
  · rw [eq,regs,IntRegs.set,Table.get_set_self]
    rfl

def SSE.limitBytes (wide high : Bool) :=
  FP.literalC (limitWord wide high) ++ FP.second wide ++ FP.ucomi wide 0xc1

theorem SSE.limit_enc (wide high : Bool) :
    SSE.Encoded (FP.literalC (limitWord wide high)) (literal (limitWord wide high)) := by
  cases wide <;> cases high <;> decide +kernel

theorem InFrame.compareLimit {high : Bool} (here : InFrame F st ws p y)
    (code : Slice im p (limitBytes wide high)) :
    Quiet X y fun z => InFrame F st ws (p+(limitBytes wide high).length) z ∧
      low z.f wide 0 = low y.f wide 0 ∧ low z.f wide 1 = point wide (limitWord wide high) ∧
      ∃ f, z.a.flags = (order wide (low y.f wide 0) (point wide (limitWord wide high))).flags f := by
  unfold limitBytes at *
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨load,compare⟩ := code.split
  refine (here.loadFloat load (limit_enc _ _)).thenDo ?_
  rintro u ⟨r,_,lhs,rhs⟩
  refine (r.vectorOp compare (ucomiOther _) (SSE.flags _ _)).mono ?_
  rintro z ⟨q,_,regs,flags⟩
  refine ⟨q,?_,?_,u.a.flags,?_⟩
  · unfold low; rw [regs]; exact lhs
  · unfold low; rw [regs]; exact rhs
  · rw [flags,lhs,rhs]

#print axioms InFrame.loadFloat
#print axioms InFrame.compareLimit

end LeanExe.X86.Execution
