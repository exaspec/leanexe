module

public import DirectX86.FrameRegister
public import DirectX86.SseOdd
public import DirectX86.SseDouble
public import DirectX86.SseConvertFrame
public import DirectX86.FloatCalculation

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

def SSE.halfBytes : List UInt8 :=
  [0x48,0x89,0xc1] ++ ([0x83,0xe1,1] ++ ([0x48,0xd1,0xe8] ++ [0x48,0x09,0xc8]))

theorem InFrame.halve (here : InFrame F st ws p y) (code : Slice im p halfBytes) :
    Quiet X y fun z => InFrame F st ws (p+halfBytes.length) z ∧
      z.a.gpr.get .rax = odd (y.a.gpr.get .rax) := by
  unfold halfBytes at *
  simp only [List.length_append,← Nat.add_assoc]
  obtain ⟨mov,t⟩ := code.split
  obtain ⟨mask,t⟩ := t.split
  obtain ⟨shift,join⟩ := t.split
  refine (here.setReg mov ?_ (SetsKeepingDF.mov (g := .rcx) (src := .rax)) (by decide)).thenDo ?_
  · decide +kernel
  rintro x ⟨r,hx,_⟩
  refine (r.setReg mask ?_ maskDF (by decide)).thenDo ?_
  · decide +kernel
  rintro u ⟨s,hu,_⟩
  refine (s.setReg shift ?_ halfDF (by decide)).thenDo ?_
  · decide +kernel
  rintro v ⟨t,hv,_⟩
  refine (t.setReg join ?_ (binaryDF .or) (by decide)).mono ?_
  · decide +kernel
  rintro z ⟨q,hz,_⟩
  refine ⟨q,?_⟩
  simp only [hz,hv,hu,hx,Table.get_set_self,Table.get_set]
  rfl

theorem InFrame.double (here : InFrame F st ws p y)
    (code : Slice im p [FP.scalarPrefix wide,0x0f,0x58,0xc0]) :
    Quiet X y fun z => InFrame F st ws (p+4) z ∧
      low z.f wide 0 = computed .add (low y.f wide 0) (low y.f wide 0) := by
  refine (here.vectorOp code (selfAdd _) (SSE.binary wide .add 0).run).mono ?_
  rintro z ⟨r,_,eq⟩
  erw [eq,arithmeticValue wide .add _ here.1.fp]
  exact ⟨r,rfl⟩

theorem SSE.signedNat (x : U64) (h : x.toNat < 2^63) : x.toInt = (x.toNat : Int) := by
  unfold Bits.toInt Bits.toNat at *
  rw [BitVec.toInt_eq_msb_cond,BitVec.msb_eq_decide]
  simpa using h

theorem InFrame.large (here : InFrame F st ws p y)
    (code : Slice im p halfBytes) (convert : Slice im (p+halfBytes.length) (cvtBytes wide))
    (add : Slice im (p+halfBytes.length+(cvtBytes wide).length) [FP.scalarPrefix wide,0x0f,0x58,0xc0])
    (above : 2^63 ≤ (y.a.gpr.get .rax).toNat) :
    Quiet X y fun z =>
      InFrame F st ws (p+halfBytes.length+(cvtBytes wide).length+4) z ∧
      SSE.bits (low z.f wide 0) = (fromSigned wide (y.a.gpr.get .rax).toNat).zext 64 := by
  refine (here.halve code).thenDo ?_
  rintro u ⟨r,oddEq⟩
  refine (r.convert convert (cvt64 _)).thenDo ?_
  rintro v ⟨r',eq⟩
  refine (r'.double add).mono ?_
  rintro z ⟨r'',res⟩
  have hi : (y.a.gpr.get .rax).toNat < 2^64 := (y.a.gpr.get .rax).isLt
  have bound : (odd (y.a.gpr.get .rax)).toNat < 2^63 := by
    rw [odd_correct]
    exact (half_limit above hi).2
  have ext (x : U64) : x.zext (width true) = x := BitVec.setWidth_eq _
  erw [oddEq,ext,signedNat _ bound,odd_correct] at eq
  rw [res,eq]
  exact ⟨r'',double_half wide above hi⟩

#print axioms InFrame.halve
#print axioms InFrame.large

end LeanExe.X86.Execution
