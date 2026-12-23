module

public import DirectX86.Canonical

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

def SSE.testBit (wide : Bool) (b : Bool) : Value wide :=
  (Bits.ofBool 1 b).sext (width wide)

def SSE.Test.answer (t : Test) (wide : Bool) (x y : Value wide) :=
  t.predicate.answer (order wide x y)

theorem SSE.Test.agrees (t : Test) (wide : Bool) :
    Agrees (SSE.predicate wide t.predicate)
      (fun x y => testBit wide (t.answer wide x y)) := by
  intro f std x y
  unfold testBit Test.answer order
  dsimp only
  erw [← unpack std wide x,← unpack std wide y]
  cases wide <;> rfl

theorem SSE.takeBit (wide : Bool) (b : Bool) :
    bit (((testBit wide b).zext 32).zext 64) = (if b then 1#64 else 0#64) := by
  cases wide <;> cases b <;> decide +kernel

theorem SSE.maskCode : SSE.Encoded [0x83,0xe0,1] bitMask := by
  decide +kernel

theorem InFrame.compareFloat (here : InFrame F st ws p y) (test : Test)
    (code : Slice im p (FP.input wide ++ FP.second wide ++ test.bytes wide ++
      FP.outputBits false ++ [0x83,0xe0,1])) :
    Quiet X y fun z => InFrame F st ws (p + (FP.input wide ++ FP.second wide ++
      test.bytes wide ++ FP.outputBits false ++ [0x83,0xe0,1]).length) z ∧
      z.a.gpr.get .rax = if test.answer wide ((y.a.gpr.get .rax).zext (width wide))
        ((y.a.gpr.get .rcx).zext (width wide)) then 1#64 else 0#64 := by
  obtain ⟨head,finish⟩ := code.split
  obtain ⟨start,save⟩ := head.split
  rw [List.length_append,← Nat.add_assoc,List.length_append,← Nat.add_assoc]
  rw [List.length_append,← Nat.add_assoc] at finish
  refine (here.binaryOp start (test.encoded wide) (SSE.compare _ _) (test.agrees wide)).thenDo ?_
  rintro mid ⟨r,xmm0⟩
  refine (r.vectorOp save (outputBits _) (SSE.toInt _)).thenDo ?_
  rintro next ⟨u,out,_⟩
  refine (u.vectorOp finish maskCode mask).mono ?_
  rintro last ⟨v,result,_⟩
  have low32 : low mid.f false 0 = (low mid.f wide 0).zext 32 :=
    (SSE.lower (mid.f.vec.get 0) (show 32 ≤ width wide by cases wide <;> decide)).symm
  refine ⟨v,?_⟩
  rw [result,out]
  simp only [IntRegs.set,Table.get_set_self,low32,xmm0]
  exact takeBit _ _

#print axioms InFrame.compareFloat

end LeanExe.X86.Execution
