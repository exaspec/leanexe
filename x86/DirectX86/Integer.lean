module

public import DirectX86.Assembler

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

/-- Scalar operators receive the left or only word in RAX and the right
word in RCX. Narrow words have zero upper halves. -/
structure Scalar where
  arg : ValueType
  result : ValueType
  binary : Bool
  emit : {B : Type} → [TextBuffer B] → Emit B Unit

def unary (src dst : ValueType) (bs : List UInt8) : Scalar :=
  ⟨src, dst, false, fun {_} _ => raw bs⟩

def bin (src dst : ValueType) (bs : List UInt8) : Scalar :=
  ⟨src, dst, true, fun {_} _ => raw bs⟩

def setcc (cc : UInt8) : List UInt8 := [0x0f,0x90+cc,0xc0,0x0f,0xb6,0xc0]

def compareWords (t : ValueType) (cc : UInt8) :=
  bin t .i32 ([0x48,0x39,0xc8] ++ setcc cc)

def zeroTest (t : ValueType) := unary t .i32 ([0x48,0x85,0xc0] ++ setcc 4)

def alu64 (op : X86.Demo.BinOp) := bin .i64 .i64 (binaryBytes op)

def divide (fault : Label) (remainder : Bool) : Scalar :=
  ⟨.i64, .i64, true, fun {_} _ => do
    raw [0x48,0x85,0xc9]
    jcc 4 fault
    raw [0x31,0xd2,0x48,0xf7,0xf1]
    if remainder then raw [0x48,0x89,0xd0]⟩

def integer (fault : Label) : Instruction → Option Scalar
  | .eqz => some (zeroTest .i32)
  | .eqzI64 => some (zeroTest .i64)
  | .eq => some (compareWords .i32 4)
  | .ltU => some (compareWords .i32 2)
  | .gtU => some (compareWords .i32 7)
  | .leU => some (compareWords .i32 6)
  | .geU => some (compareWords .i32 3)
  | .eqI64 => some (compareWords .i64 4)
  | .neI64 => some (compareWords .i64 5)
  | .ltUI64 => some (compareWords .i64 2)
  | .leUI64 => some (compareWords .i64 6)
  | .geUI64 => some (compareWords .i64 3)
  | .ltSI64 => some (compareWords .i64 12)
  | .leSI64 => some (compareWords .i64 14)
  | .add => some (bin .i32 .i32 [0x01,0xc8])
  | .and => some (bin .i32 .i32 [0x21,0xc8])
  | .addI64 => some (alu64 .add)
  | .subI64 => some (alu64 .sub)
  | .mulI64 => some (alu64 .mul)
  | .andI64 => some (alu64 .and)
  | .orI64 => some (alu64 .or)
  | .xorI64 => some (alu64 .xor)
  | .divUI64 => some (divide fault false)
  | .remUI64 => some (divide fault true)
  | .shlI64 => some (bin .i64 .i64 [0x48,0xd3,0xe0])
  | .shrUI64 => some (bin .i64 .i64 [0x48,0xd3,0xe8])
  | .shrSI64 => some (bin .i64 .i64 [0x48,0xd3,0xf8])
  | .wrapI64 => some (unary .i64 .i32 [0x89,0xc0])
  | .extendUI32 => some (unary .i32 .i64 [])
  | .extend8S => some (unary .i32 .i32 [0x0f,0xbe,0xc0])
  | _ => none

end LeanExe.X86.Native
