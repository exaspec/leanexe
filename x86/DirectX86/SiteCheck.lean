module

public import DirectX86.StackCheck

/-! Reconstruct the vector slot and check all three instructions against
Rattle's portable encodings after the relative address has been patched. -/

@[expose] public section

open X86 X86.Insn X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot

def loadVector (slot : Nat) : Instr :=
  .move (.lea .b64 .rsi ⟨.ss, .regs (some .rsp) none, disp slot, .b64⟩)

def displacement (atByte target : Nat) : Bits 64 :=
  Bits.ofNat 64 target - Bits.ofNat 64 (atByte + 16)

def checkSite (bytes : List Byte) (atByte target slot : Nat) : Bool :=
  bytes.length == 16 &&
    matchesOp bytes 0 3 (mov .rdi .r12) &&
    matchesOp bytes 3 8 (loadVector slot) &&
    encodePortably (Encode.baseline .long64 [])
      (.branch (.call .b64 (displacement atByte target))) == some (bytes.drop 11)

def testStatus : Instr :=
  .arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax)))

def statusOK (bytes : List Byte) (offset : Bits 64) : Bool :=
  bytes.length == 8 && matchesOp bytes 0 2 testStatus &&
    matchesOp bytes 2 6 (.branch (.jcc .notEqual .b64 offset))

end LeanExe.X86.Link
