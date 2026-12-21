module

public import DirectX86.Displaced
public import DirectX86.DispatchOps

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

theorem offset (x : Bits 32) :
    [0xb9] ++ x.toBytes ∈ portable (Dispatch.imm .rcx x) := by
  apply immediate (prefixBytes := [0xb9]) (suffix := x.toBytes)
    (longForm 0xb8 [opSize .b32, opcodeGpr .rcx])
  · exact List.mem_cons_self
  · decide +kernel
  · exact (by decide : 1 + 4 ≤ 15)

theorem offsetWord (d : UInt32) :
    ([0xb9] ++ word d.toNat).map UInt8.toBitVec ∈ portable (Dispatch.imm .rcx d.toBitVec) := by
  rw [List.map_append, word_map d.toNat_lt]
  change [0xb9] ++ Bits.toBytes (BitVec.ofNat 32 d.toBitVec.toNat) ∈ _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact offset _

#print axioms offsetWord

end LeanExe.X86.Native.Bytes
