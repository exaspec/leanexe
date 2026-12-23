module

public import DirectX86.SelectBody

/-! Inspect both ends of each function *after* relocation. The reserve and
charge immediates are patched independently of their copies at the exit. -/

@[expose] public section

open X86 X86.Insn

namespace LeanExe.X86.Slot

/-- Use any portable encoding. The shortest encoding may omit the
displacement or use a signed byte. The stack emitter always uses disp32. -/
def matchesOp (code : List Byte) (off len : Nat) (i : Instr) : Bool :=
  off + len ≤ code.length &&
    (portableEncodings (Encode.baseline .long64 []) i).contains ((code.drop off).take len)

end LeanExe.X86.Slot

namespace LeanExe.X86.Budget

def prefixBytes (charge : Nat) : List Byte :=
  ([0xb8] ++ Native.word charge ++
    [0x48,0x39,0x47,32,0x73,6,0xb8,4,0,0,0,0xc3]).map UInt8.toBitVec

def check (charge : Nat) (code : List Byte) : Bool :=
  let load := Instr.move (.mov .b32 (.reg (.low .rax) (.imm (Bits.ofNat 32 charge))))
  charge < 2^31 && code == prefixBytes charge &&
    encodePortably (Encode.baseline .long64 []) load == some (code.take 5)

end LeanExe.X86.Budget

namespace LeanExe.X86.Native

def reserveBytes (size : Nat) : List UInt8 :=
  [0x48,0x29,0x47,32, 0x41,0x54, 0x41,0x55, 0x49,0x89,0xfc, 0x49,0x89,0xf5,
    0x48,0x81,0xec] ++ word size

def restoreBytes (charge size : Nat) : List UInt8 :=
  [0x49,0x81,0x44,0x24,32] ++ word charge ++ [0x48,0x81,0xc4] ++ word size ++
    [0x41,0x5d, 0x41,0x5c, 0xc3]

def stackOp (op : AluOp) (size : Nat) : Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low .rsp) (.imm (Bits.ofNat 64 size)))) .set)

def refundOp (charge : Nat) : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.mem .unlocked ⟨.ds, .regs (some .r12) none, 32, .b64⟩
    (.imm (Bits.ofNat 64 charge)))) .set)

/-- Validate the patched imm32 forms even when a shorter form exists. -/
def frameOps (size charge : Nat) : Bool :=
  let before := (reserveBytes size).map UInt8.toBitVec
  let after := (restoreBytes charge size).map UInt8.toBitVec
  Slot.matchesOp before 14 7 (stackOp .sub size) &&
    Slot.matchesOp after 0 9 (refundOp charge) &&
    Slot.matchesOp after 9 7 (stackOp .add size)

def checkFrame (fn : Wasm.Function) (extra size charge : Nat)
    (guardBytes reserve restore : List UInt8) : Bool :=
  size % 16 == 8 && 8 * (fn.params.length + fn.locals.length + fn.results.length) ≤ size &&
    charge == size + 24 + 8 * extra &&
    Budget.check charge (guardBytes.map UInt8.toBitVec) &&
    reserve == reserveBytes size && restore == restoreBytes charge size &&
    frameOps size charge

def readWord (code : ByteArray) (atByte : Nat) : Nat :=
  let b := fun i => (code.data[atByte+i]?.getD 0).toNat
  b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3))

end LeanExe.X86.Native
