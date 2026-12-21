module

public import DirectX86.Immediate

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

theorem jump (x : Bits 32) :
    0xe9 :: x.toBytes ∈ portable (.branch (.jmp .b64 (x.sext 64))) := by
  apply immediate (prefixBytes := [0xe9]) (suffix := x.toBytes)
    (longForm 0xe9 [branchOpSize .b64])
  · rw [forms, branchForms, signed32]
    exact List.mem_append_right _ List.mem_cons_self
  · decide +kernel
  · exact (by decide : 1 + 4 ≤ 15)

theorem call (x : Bits 32) :
    0xe8 :: x.toBytes ∈ portable (.branch (.call .b64 (x.sext 64))) := by
  apply immediate (prefixBytes := [0xe8]) (suffix := x.toBytes)
    (longForm 0xe8 [branchOpSize .b64])
  · rw [forms, branchForms, signed32]
    exact List.mem_cons_self
  · decide +kernel
  · exact (by decide : 1 + 4 ≤ 15)

theorem branch (c : Cond) (x : Bits 32) :
    0x0f :: (0x80 + (condCode c).toUInt8).toBitVec :: x.toBytes ∈
      portable (.branch (.jcc c .b64 (x.sext 64))) := by
  apply immediate (prefixBytes := [0x0f,(0x80 + (condCode c).toUInt8).toBitVec])
    (suffix := x.toBytes) (longForm 0x0f80 [branchOpSize .b64, Encode.cond c])
  · rw [forms, branchForms, signed32]
    exact List.mem_append_right _ List.mem_cons_self
  · cases c <;> decide +kernel
  · exact (by decide : 2 + 4 ≤ 15)

#print axioms jump
#print axioms call
#print axioms branch

end LeanExe.X86.Native.Bytes
