module

public import DirectX86.Displaced
public import DirectX86.StoreOps

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

set_option maxHeartbeats 700000 in
theorem globalRead (x : Bits 32) :
    [0x48,0x8b,0x81] ++ x.toBytes ∈ portable (Bounds.readData .rax .rcx (x.sext 64)) := by
  apply memory (head := [0x48,0x8b]) (suffix := 0x81::x.toBytes)
    (loadForm .rax .ds .rcx (x.sext 64))
  · rw [Bounds.readData,forms,moveForms]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · rfl'
  · change (displaced 1 [] 2 1 32 (x.sext 64)).map (modrmBytes 0) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 5 ≤ 15)

set_option maxHeartbeats 700000 in
theorem globalWrite (x : Bits 32) :
    [0x48,0x89,0x81] ++ x.toBytes ∈ portable (Bounds.storeAt .rcx .rax (x.sext 64)) := by
  apply memory (head := [0x48,0x89]) (suffix := 0x81::x.toBytes)
    (longForm 0x88 [opSizeOrByte .b64,
      join [mem ⟨.ds,.regs (some .rcx) none,x.sext 64,.b64⟩,regGpr .rax]])
  · rw [Bounds.storeAt,forms,moveForms]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))
  · rfl'
  · change (displaced 1 [] 2 1 32 (x.sext 64)).map (modrmBytes 0) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 5 ≤ 15)

#print axioms globalRead
#print axioms globalWrite

end LeanExe.X86.Native.Bytes
