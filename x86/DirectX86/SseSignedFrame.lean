module

public import DirectX86.SseSignedSelect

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

theorem SSE.max32DF :
    SetsKeepingDF (Dispatch.imm .rcx 0x7fffffff#32) .rcx (fun _ => 0x7fffffff#64) :=
  fun _ _ _ _ k => Dispatch.setImm (k _ rfl)

def SSE.signedBytes : List UInt8 :=
  FP.input false ++ [0xf3,0x0f,0x2c,0xc0] ++
    (FP.literalC 0x4f000000 ++ FP.second false) ++ [0xb9,0xff,0xff,0xff,0x7f] ++
    [0x31,0xd2] ++ FP.ucomi false 0xc1 ++ chooseBytes

theorem InFrame.signed (here : InFrame F st ws p y)
    (code : Slice im p signedBytes) :
    Quiet X y fun z => InFrame F st ws (p+signedBytes.length) z ∧
      z.a.gpr.get .rax = Bits.zext 64 (clamp ((y.a.gpr.get .rax).zext (width false))) := by
  unfold signedBytes at *
  obtain ⟨head,select⟩ := code.split
  obtain ⟨head,compare⟩ := head.split
  obtain ⟨head,zero⟩ := head.split
  obtain ⟨head,max⟩ := head.split
  obtain ⟨head,load⟩ := head.split
  obtain ⟨input,cvt⟩ := head.split
  simp only [List.length_append,← Nat.add_assoc] at load max zero compare select ⊢
  refine (here.vectorOp input (SSE.input _) (fromInt _ _ _)).thenDo ?_
  rintro a ⟨r,_,xmm,_⟩
  refine (r.truncate cvt cvtt32).thenDo ?_
  rintro b ⟨r',res,vec⟩
  refine (r'.loadFloat load ?_).thenDo ?_
  · decide +kernel
  rintro c ⟨r,ha,x0,x1⟩
  refine (r.setReg max ?_ max32DF (by decide)).thenDo ?_
  · decide +kernel
  rintro d ⟨r',hd,fd⟩
  refine (r'.setReg zero ?_ (GPR.xor32 .rdx) (by decide)).thenDo ?_
  · decide +kernel
  rintro e ⟨r,he,fe⟩
  refine (r.vectorOp compare (ucomiOther _) (SSE.flags _ _)).thenDo ?_
  rintro u ⟨r',hu,_,flags⟩
  refine r'.selectSigned (f := e.a.flags) select ?_ ?_ ?_ ?_
  · rw [flags,fe,fd,x0,x1,← xmm]
    unfold low
    rw [vec]
  · rw [xmm] at res
    simp [hu,he,hd,Table.get_set,ha,res]
  · simp [hu,he,hd,Table.get_set]
  · simp [hu,he,Table.get_set]

#print axioms InFrame.signed

end LeanExe.X86.Execution
