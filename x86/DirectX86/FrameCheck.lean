module

public import DirectX86.SelectBody

/-! Inspect both ends of each function *after* relocation. The reserve and
charge immediates are patched independently of their copies at the exit. -/

@[expose] public section

open X86 X86.Insn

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

def checkFrame (fn : Wasm.Function) (extra size charge : Nat)
    (guardBytes reserve restore : List UInt8) : Bool :=
  size % 16 == 8 && 8 * (fn.params.length + fn.locals.length + fn.results.length) ≤ size &&
    charge == size + 24 + 8 * extra &&
    Budget.check charge (guardBytes.map UInt8.toBitVec) &&
    reserve == reserveBytes size && restore == restoreBytes charge size

def readWord (code : ByteArray) (atByte : Nat) : Nat :=
  let b := fun i => (code.data[atByte+i]?.getD 0).toNat
  b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3))

end LeanExe.X86.Native
