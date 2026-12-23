module

public import DirectX86.FrameCheck

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

abbrev portable (op : Instr) := portableEncodings (baseline .long64 []) op

theorem full {i : Instr} {bs : List Byte} (f : Form)
    (form : f ∈ forms i) (lasts : f.operands.needs.all Need.lasts = true)
    (valid : (variations (baseline .long64 [])).all (fun d => f.valid d) = true)
    (bytes : f.bytes 2 (baseline .long64 []) = some bs) : bs ∈ portable i := by
  refine List.mem_flatMap.mpr ⟨2, by simp, List.mem_filterMap.mpr ⟨f, ?_, ?_⟩⟩
  · exact List.mem_filter.mpr ⟨form,lasts⟩
  · refine Option.filter_eq_some_iff.mpr ⟨bytes, List.all_eq_true.mpr fun d hd => ?_⟩
    exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp valid d hd))

def imm32 (x : Bits 32) : Encode.Operands := { blank with imm := x.toBytes }

theorem narrow_wide (x : Bits 32) : (x.sext 64).zext 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Bits.sext, Bits.zext, BitVec.signExtend]
  rw [BitVec.toInt_eq_msb_cond]
  split <;> omega

theorem signed32 (x : Bits 32) : signedFor .b64 (x.sext 64) = imm32 x := by
  change signed 32 (x.sext 64) = _
  simp only [signed, signedBytes, narrow_wide]
  have wide : (x.sext 64).zext 64 = x.sext 64 := by simp [Bits.zext]
  rw [wide, beq_self_eq_true]
  rfl

def longForm (opcode : Nat) (ops : List Encode.Operands) : Form :=
  ⟨opcode, ⟨.legacy, [], .unscaled⟩, join ops⟩

def withImm (f : Form) (bytes : List Byte) : Form :=
  {f with operands.imm := bytes}

def formOK (f : Form) (code : List Byte) : Bool :=
  f.operands.needs.all Need.lasts &&
  (variations (baseline .long64 [])).all (fun d => f.valid d) &&
  f.valid (baseline .long64 []) && f.operands.recorded.isNone &&
  headBytes (f.head (baseline .long64 [])) == code

theorem fields {i : Instr} {head args value : List Byte} (f : Form)
    (form : f ∈ forms i) (ok : formOK f head = true)
    (operands : f.operandBytes 2 (baseline .long64 []) = some args)
    (imm : f.operands.imm = value) (bound : head.length + args.length + value.length ≤ 15) :
    head ++ args ++ value ∈ portable i := by
  simp only [formOK, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨lasts,all⟩,valid⟩,empty⟩,bytes⟩ := ok
  refine full _ form lasts all ?_
  have lim : ((head ++ args ++ value).length ≤ᵇ maxLength) = true := by
    rw [leb_iff, List.length_append, List.length_append]
    exact bound
  rw [Form.bytes, operands]
  simp only [Option.bind_some, bytes, valid, empty, imm, lim]
  rfl

def immedOK (f : Form) (code : List Byte) : Bool :=
  formOK f code && f.operandBytes 2 (baseline .long64 []) == some []

theorem immediate {i : Instr} {prefixBytes suffix : List Byte} (f : Form)
    (form : withImm f suffix ∈ forms i)
    (ok : immedOK f prefixBytes = true) (bound : prefixBytes.length + suffix.length ≤ 15) :
    prefixBytes ++ suffix ∈ portable i := by
  obtain ⟨fixed,none⟩ := Bool.and_eq_true_iff.mp ok
  have checked := fields (withImm f suffix) (head := prefixBytes) (args := []) (value := suffix)
    form fixed (eq_of_beq none) rfl bound
  rwa [List.append_nil] at checked

#print axioms immediate

end LeanExe.X86.Native.Bytes
