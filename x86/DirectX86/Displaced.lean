module

public import DirectX86.WordForm
public import DirectX86.StackCheck

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

def modOK (f : Form) (code : List Byte) : Bool :=
  formOK f code && f.operands.imm.isEmpty

theorem memory {i : Instr} {head suffix : List Byte} (f : Form)
    (form : f ∈ forms i) (ok : modOK f head = true)
    (args : f.operandBytes 2 (baseline .long64 []) = some suffix)
    (bound : head.length + suffix.length ≤ 15) : head ++ suffix ∈ portable i := by
  obtain ⟨fixed,empty⟩ := Bool.and_eq_true_iff.mp ok
  have checked := fields f form fixed args (List.isEmpty_iff.mp empty) bound
  rwa [List.append_nil] at checked

theorem displaced32 (rm unit : Nat) (sib : List Byte) (x : Bits 32) :
    displaced rm sib 2 unit 32 (x.sext 64) = some ⟨2,rm,sib ++ x.toBytes⟩ := by
  have wide : (x.sext 64).zext 64 = x.sext 64 := by simp [Bits.zext]
  simp only [displaced, signedBytes, narrow_wide, wide, beq_self_eq_true, ↓reduceIte]
  rfl

def loadForm (g : Gpr) (seg : Seg) (base : Gpr) (disp : Bits 64) : Form :=
  longForm 0x8a [opSizeOrByte .b64, regGpr g, mem ⟨seg, .regs (some base) none, disp, .b64⟩]

theorem load_mem (g : Gpr) (x : Bits 64) :
    loadForm g .ss .rsp x ∈ forms (Slot.load g x) := by
  rw [Slot.load, forms, moveForms]
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

set_option maxHeartbeats 700000 in
theorem loadA (x : Bits 32) :
    [0x48,0x8b,0x84,0x24] ++ x.toBytes ∈ portable (Slot.load .rax (x.sext 64)) := by
  apply memory (head := [0x48,0x8b]) (suffix := 0x84::0x24::x.toBytes)
    (loadForm .rax .ss .rsp (x.sext 64)) (load_mem _ _)
  · rfl'
  · change (displaced 4 [0x24] 2 1 32 (x.sext 64)).map (modrmBytes 0) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 6 ≤ 15)

set_option maxHeartbeats 700000 in
theorem loadC (x : Bits 32) :
    [0x48,0x8b,0x8c,0x24] ++ x.toBytes ∈ portable (Slot.load .rcx (x.sext 64)) := by
  apply memory (head := [0x48,0x8b]) (suffix := 0x8c::0x24::x.toBytes)
    (loadForm .rcx .ss .rsp (x.sext 64)) (load_mem _ _)
  · rfl'
  · change (displaced 4 [0x24] 2 1 32 (x.sext 64)).map (modrmBytes 1) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 6 ≤ 15)

def storeForm (x : Bits 64) : Form :=
  longForm 0x88 [opSizeOrByte .b64, join [mem ⟨.ss, .regs (some .rsp) none, x, .b64⟩, regGpr .rax]]

set_option maxHeartbeats 700000 in
theorem saveA (x : Bits 32) :
    [0x48,0x89,0x84,0x24] ++ x.toBytes ∈ portable (Slot.store (x.sext 64)) := by
  apply memory (head := [0x48,0x89]) (suffix := 0x84::0x24::x.toBytes)
    (storeForm (x.sext 64))
  · rw [Slot.store, forms, moveForms]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))
  · rfl'
  · change (displaced 4 [0x24] 2 1 32 (x.sext 64)).map (modrmBytes 0) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 6 ≤ 15)

def vectorInstr (x : Bits 64) : Instr :=
  .move (.lea .b64 .rsi ⟨.ss,.regs (some .rsp) none,x,.b64⟩)

set_option maxHeartbeats 700000 in
theorem vector (x : Bits 32) :
    [0x48,0x8d,0xb4,0x24] ++ x.toBytes ∈ portable (vectorInstr (x.sext 64)) := by
  apply memory (head := [0x48,0x8d]) (suffix := 0xb4::0x24::x.toBytes)
    (longForm 0x8d [opSize .b64, regGpr .rsi,
      mem ⟨.ss,.regs (some .rsp) none,x.sext 64,.b64⟩])
  · exact List.mem_cons_self
  · rfl'
  · change (displaced 4 [0x24] 2 1 32 (x.sext 64)).map (modrmBytes 6) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 6 ≤ 15)

theorem literal (x : Bits 64) :
    [0x48,0xb8] ++ x.toBytes ∈ portable (movImm .rax x) := by
  apply immediate (prefixBytes := [0x48,0xb8]) (suffix := x.toBytes)
    (longForm 0xb8 [opSize .b64, opcodeGpr .rax])
  · exact List.mem_cons_self
  · decide +kernel
  · exact (by decide : 2 + 8 ≤ 15)

#print axioms loadA
#print axioms saveA
#print axioms vector
#print axioms literal

end LeanExe.X86.Native.Bytes
