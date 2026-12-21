module

public import DirectX86.Integer

@[expose] public section

/-! IEEE scalar operations with round-to-nearest, gradual underflow and
masked exceptions. Numeric NaNs are canonicalized as in Talos. Bitwise
operations retain payloads. -/

open Wasm

namespace LeanExe.X86.Native

namespace FP

def ty (wide : Bool) : ValueType := if wide then .f64 else .f32

def scalarPrefix (wide : Bool) : UInt8 := if wide then 0xf2 else 0xf3

def transfer (wide : Bool) (op operands : UInt8) : List UInt8 :=
  (if wide then [0x66,0x48] else [0x66]) ++ [0x0f, op, operands]

def input (wide : Bool) := transfer wide 0x6e 0xc0
def second (wide : Bool) := transfer wide 0x6e 0xc9
def outputBits (wide : Bool) := transfer wide 0x7e 0xc0

def ucomi (wide : Bool) (operands : UInt8) : List UInt8 :=
  (if wide then [0x66] else []) ++ [0x0f,0x2e,operands]

def literalC (x : UInt64) := [0x48,0xb9] ++ le 8 x.toNat

/-- UCOMI with itself sets PF just for a NaN. -/
def canonical (wide : Bool) : List UInt8 :=
  ucomi wide 0xc0 ++ outputBits wide ++
  literalC (if wide then 0x7ff8000000000000 else 0x7fc00000) ++ [0x48,0x0f,0x4a,0xc1]

def arithmetic (wide : Bool) (op : UInt8) :=
  bin (ty wide) (ty wide) (input wide ++ second wide ++
    [scalarPrefix wide,0x0f,op,0xc1] ++ canonical wide)

def comparison (wide : Bool) (predicate : UInt8) :=
  bin (ty wide) .i32 (input wide ++ second wide ++
    [scalarPrefix wide,0x0f,0xc2,0xc1,predicate] ++ outputBits false ++ [0x83,0xe0,1])

def sqrt (wide : Bool) := unary (ty wide) (ty wide)
  (input wide ++ [scalarPrefix wide,0x0f,0x51,0xc0] ++ canonical wide)

/-- For the upper half, shift right with a sticky bit and double the
rounded result. This avoids rounding through an intermediate double. -/
def fromUnsigned (wide : Bool) : Scalar :=
  ⟨.i64, ty wide, false, fun {_} _ => do
    let small ← fresh
    let done ← fresh
    let convert := [scalarPrefix wide,0x48,0x0f,0x2a,0xc0]
    raw [0x48,0x85,0xc0]
    jcc 9 small
    raw [0x48,0x89,0xc1,0x83,0xe1,1,0x48,0xd1,0xe8,0x48,0x09,0xc8]
    raw convert
    raw [scalarPrefix wide,0x0f,0x58,0xc0]
    jump done
    mark small
    raw convert
    mark done
    raw (outputBits wide)⟩

def toUnsigned (wide : Bool) : Scalar :=
  ⟨ty wide, .i64, false, fun {_} _ => do
    let clampZero ← fresh
    let large ← fresh
    let small ← fresh
    let done ← fresh
    let cvt := [scalarPrefix wide,0x48,0x0f,0x2c,0xc0]
    raw (input wide ++ [0x66,0x0f,0xef,0xc9] ++ ucomi wide 0xc1)
    jcc 6 clampZero  -- negative, zero or unordered
    raw (literalC (if wide then 0x43f0000000000000 else 0x5f800000) ++ second wide ++ ucomi wide 0xc1)
    jcc 3 large
    raw (literalC (if wide then 0x43e0000000000000 else 0x5f000000) ++ second wide ++ ucomi wide 0xc1)
    jcc 2 small
    raw [scalarPrefix wide,0x0f,0x5c,0xc1]
    raw (cvt ++ [0x48,0x0f,0xba,0xe8,63])
    jump done
    mark small
    raw cvt
    jump done
    mark large
    raw [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff]
    jump done
    mark clampZero
    raw [0x31,0xc0]
    mark done⟩

/-- CVTTSS2SI returns INT_MIN for negative overflow. Select INT_MAX
for positive overflow and zero for unordered. -/
def toSigned : Scalar := unary .f32 .i32
  (input false ++ [0xf3,0x0f,0x2c,0xc0] ++ literalC 0x4f000000 ++ second false ++
    [0xb9,0xff,0xff,0xff,0x7f,0x31,0xd2] ++ ucomi false 0xc1 ++
    [0x0f,0x43,0xc1,0x0f,0x4a,0xc2])

end FP

open FP in
def floating : Instruction → Option Scalar
  | .f32Add => some (arithmetic false 0x58)
  | .f32Sub => some (arithmetic false 0x5c)
  | .f32Mul => some (arithmetic false 0x59)
  | .f32Div => some (arithmetic false 0x5e)
  | .f64Add => some (arithmetic true 0x58)
  | .f64Sub => some (arithmetic true 0x5c)
  | .f64Mul => some (arithmetic true 0x59)
  | .f64Div => some (arithmetic true 0x5e)
  | .f32Sqrt => some (sqrt false)
  | .f64Sqrt => some (sqrt true)
  | .f32Eq => some (comparison false 0)
  | .f32Lt => some (comparison false 1)
  | .f32Le => some (comparison false 2)
  | .f64Eq => some (comparison true 0)
  | .f64Lt => some (comparison true 1)
  | .f64Le => some (comparison true 2)
  | .f32Nearest => some (unary .f32 .f32
      (input false ++ [0x66,0x0f,0x3a,0x0a,0xc0,8] ++ canonical false))
  | .f32Abs => some (unary .f32 .f32 [0x25,0xff,0xff,0xff,0x7f])
  | .f64Abs => some (unary .f64 .f64 [0x48,0x0f,0xba,0xf0,63])
  | .f32ConvertI32S => some (unary .i32 .f32 ([0xf3,0x0f,0x2a,0xc0] ++ outputBits false))
  | .f32ConvertI64U => some (fromUnsigned false)
  | .f64ConvertI64U => some (fromUnsigned true)
  | .i32TruncSatF32S => some toSigned
  | .i64TruncSatF32U => some (toUnsigned false)
  | .i64TruncSatF64U => some (toUnsigned true)
  | .f32DemoteF64 => some (unary .f64 .f32
      (input true ++ [0xf2,0x0f,0x5a,0xc0] ++ canonical false))
  | .f64PromoteF32 => some (unary .f32 .f64
      (input false ++ [0xf3,0x0f,0x5a,0xc0] ++ canonical true))
  | .i32ReinterpretF32 => some (unary .f32 .i32 [])
  | .i64ReinterpretF64 => some (unary .f64 .i64 [])
  | .f32ReinterpretI32 => some (unary .i32 .f32 [])
  | .f64ReinterpretI64 => some (unary .i64 .f64 [])
  | _ => none

end LeanExe.X86.Native
