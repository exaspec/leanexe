module

public import DirectX86.SseConvertRun
public import DirectX86.SseConvertValue
public import DirectX86.SseInputs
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

variable {src dst : Bool}

theorem InFrame.convert (here : InFrame F st ws p y)
    (code : Slice im p bytes) (enc : SSE.Encoded bytes (cvt src dst)) :
    Quiet X y fun z => InFrame F st ws (p + bytes.length) z ∧
      low z.f dst 0 = fromSigned dst ((y.a.gpr.get .rax).zext (width src)).toInt := by
  refine (here.vectorOp code enc (cvt_run _ _)).mono ?_
  rintro z ⟨r,_,eq⟩
  rw [from_value _ _ _ here.1.fp] at eq
  exact ⟨r,eq⟩

theorem InFrame.convertBits (here : InFrame F st ws p y)
    (code : Slice im p (bytes ++ FP.outputBits dst)) (enc : SSE.Encoded bytes (cvt src dst)) :
    Quiet X y fun z => InFrame F st ws (p + (bytes ++ FP.outputBits dst).length) z ∧
      z.a.gpr.get .rax =
        (fromSigned dst ((y.a.gpr.get .rax).zext (width src)).toInt).zext 64 := by
  rw [List.length_append,← Nat.add_assoc]
  obtain ⟨a,b⟩ := code.split
  refine (here.convert a enc).thenDo ?_
  rintro mid ⟨r,eq⟩
  refine (r.vectorOp b (outputBits _) (SSE.toInt _)).mono ?_
  rintro z ⟨h,t,_⟩
  exact ⟨h,by rw [t,IntRegs.set,Table.get_set_self,eq]⟩

theorem InFrame.truncate (here : InFrame F st ws p y)
    (code : Slice im p bytes) (enc : SSE.Encoded bytes (cvtt src dst)) :
    Quiet X y fun z => InFrame F st ws (p + bytes.length) z ∧
      z.a.gpr.get .rax = (SSE.toSigned src dst (low y.f src 0)).zext 64 ∧ z.f.vec = y.f.vec := by
  refine (here.vectorOp code enc (cvtt_run _ _)).mono ?_
  rintro z ⟨r,eq,keep⟩
  exact ⟨r,by rw [eq,to_value _ _ here.1.fp,IntRegs.set,Table.get_set_self],keep⟩

theorem InFrame.castScalar (here : InFrame F st ws p y)
    (code : Slice im p (FP.input src ++ [FP.scalarPrefix src,0x0f,0x5a,0xc0] ++ FP.canonical (!src))) :
    Quiet X y fun z => InFrame F st ws (p + (FP.input src ++
        [FP.scalarPrefix src,0x0f,0x5a,0xc0] ++ FP.canonical (!src)).length) z ∧
      z.a.gpr.get .rax =
        SSE.canonical (!src) (castBits src ((y.a.gpr.get .rax).zext (width src))) := by
  simp only [List.length_append,← Nat.add_assoc]
  obtain ⟨ab,c⟩ := code.split
  rw [List.length_append,← Nat.add_assoc] at c
  obtain ⟨a,b⟩ := ab.split
  refine (here.vectorOp a (SSE.input _) (fromInt _ _ _)).thenDo ?_
  rintro mid ⟨r,_,eq,_⟩
  refine (r.vectorOp b (castEncoding _) (cast_run _)).thenDo ?_
  rintro mid' ⟨r',_,val⟩
  refine (r'.canonical c).mono ?_
  rintro z ⟨h,t⟩
  exact ⟨h,by rw [t,val,cast_value _ _ r.1.fp,eq]⟩

#print axioms InFrame.convertBits
#print axioms InFrame.truncate
#print axioms InFrame.castScalar

end LeanExe.X86.Execution
