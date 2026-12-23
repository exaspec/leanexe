module

public import DirectX86.Displaced

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

set_option maxHeartbeats 700000 in
theorem argument (x : Bits 32) :
    [0x48,0x8b,0x86] ++ x.toBytes ∈ portable (Copy.readArg (x.sext 64)) := by
  apply memory (head := [0x48,0x8b]) (suffix := 0x86::x.toBytes)
    (loadForm .rax .ds .rsi (x.sext 64))
  · rw [Copy.readArg,forms,moveForms]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · rfl'
  · change (displaced 6 [] 2 1 32 (x.sext 64)).map (modrmBytes 0) = _
    rw [displaced32]
    rfl
  · exact (by decide : 2 + 5 ≤ 15)

theorem literal64 (x : UInt64) :
    (le 8 x.toNat).map UInt8.toBitVec = Bits.toBytes x.toBitVec := by
  rw [little x.toNat_lt]
  change Bits.toBytes (BitVec.ofNat 64 x.toBitVec.toNat) = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

#print axioms argument
#print axioms literal64

end LeanExe.X86.Native.Bytes
