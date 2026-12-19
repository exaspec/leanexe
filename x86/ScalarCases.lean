import DirectX86.Object
import Interpreter.Wasm.Semantics
import LeanExe.Encoding

/-! Generate one export per scalar instruction. Get every expected result
from Talos on the decoded module, including NaN bits and division traps. -/

open Wasm LeanExe.X86.Native

def operations : List (Instruction × Scalar) :=
  let ops := ((List.range 256).filterMap fun i => Encoding.Decoder.plain i.toUInt8) ++
    [.i32TruncSatF32S, .i64TruncSatF32U, .i64TruncSatF64U]
  ops.filterMap fun i => ((integer 0 i).orElse (fun _ => floating i)).map (i, ·)

/-- Keep NaNs as integer bits when crossing the JS boundary in either direction.
The WebAssembly engine runs the same operations as the native object. -/
def unpackArg (t : ValueType) (n : Nat) : List Instruction :=
  .localGet n :: match t with
  | .i32 => [.wrapI64]
  | .f32 => [.wrapI64, .f32ReinterpretI32]
  | .f64 => [.f64ReinterpretI64]
  | _ => []

def packResult : ValueType → List Instruction
  | .i32 => [.extendUI32]
  | .f32 => [.i32ReinterpretF32, .extendUI32]
  | .f64 => [.i64ReinterpretF64]
  | _ => []

def testModule (reference : Bool) : Module := Id.run do
  let funcs := operations.zipIdx.map fun ((i, op), n) =>
    if reference then
      ({ params := [.i64,.i64], results := [.i64], typeIdx := some n,
         body := unpackArg op.arg 0 ++ (if op.binary then unpackArg op.arg 1 else []) ++
           [i] ++ packResult op.result } : Wasm.Function)
    else
      ({ params := List.replicate (if op.binary then 2 else 1) op.arg, results := [op.result],
         body := (if op.binary then [.localGet 0, .localGet 1] else [.localGet 0]) ++ [i],
         typeIdx := some n } : Wasm.Function)
  let types := funcs.map Encoding.Spec.signature
  return { funcs, types, gcTypes := types.map fun t => { comp := .func t }
           exports := operations.zipIdx.map fun ((i,_), n) =>
             ⟨if reference then s!"op{n}:{repr i}" else s!"op{n}", n⟩ }

def inputs : ValueType → List UInt64
  | .f32 => [0, 1, 0x80000000, 0x80000001, 0x007fffff, 0x00800000, 0x3f000000,
      0x3fc00000, 0x40200000, 0xbf000000, 0xc0200000, 0x4effffff, 0x4f000000,
      0xcf000001, 0x5effffff, 0x5f000000, 0x5f7fffff, 0x5f800000, 0x7f7fffff,
      0x7f800000, 0xff800000, 0xffc12345, 0x7f800001]
  | .f64 => [0, 1, 0x8000000000000000, 0x8000000000000001, 0xfffffffffffff,
      0x10000000000000, 0x3fe0000000000000, 0x3ff8000000000000, 0xc004000000000000,
      0x43dfffffffffffff, 0x43e0000000000000, 0x43efffffffffffff, 0x43f0000000000000,
      0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0xfff8123456789abc,
      0x7ff0000000000001]
  | .i32 => [0, 1, 2, 127, 128, 255, 256, 0x7fffffff, 0x80000000, 0xffffffff]
  | _ => [0, 1, 2, 3, 31, 32, 63, 64, 65, 0xffffffff, 0x100000000,
      0x1000001, 0x20000000000001, 0x7fffffffffffffff, 0x8000000000000000,
      0x8000008000000001, 0x8000000000000401, 0xfffffffffffffffe, 0xffffffffffffffff]

def value (x : UInt64) : ValueType → Value
  | .i32 => .i32 x.toUInt32
  | .f32 => .f32 x.toUInt32
  | .f64 => .f64 x
  | _ => .i64 x

def bits : Value → UInt64
  | .i32 x | .f32 x => x.toUInt64
  | .i64 x | .f64 x => x
  | _ => 0

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected output directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  let bytes ← IO.ofExcept (Encoding.encode (testModule false))
  IO.FS.writeBinFile (root / "scalar-reference.wasm") (← IO.ofExcept (Encoding.encode (testModule true)))
  let (m, image) ← IO.ofExcept (fromWasm bytes)
  let data ← IO.ofExcept (Object.describe m image)
  IO.FS.writeBinFile (root / "scalar.o") (Object.elf image.code data)
  IO.FS.withFile (root / "scalar.txt") .write fun file => do
    for (i, op) in operations, n in [:operations.length] do
      for a in inputs op.arg do
        for b in (if op.binary then inputs op.arg else [0]) do
          let args := (if op.binary then [value b op.arg] else []) ++ [value a op.arg]
          let (status, expected) : Nat × UInt64 ← match Wasm.run 1 m n (m.initialStore : Store Unit) args .empty with
            | .Success [x] _ => pure (0, bits x)
            | .Trap _ "integer divide by zero" => pure (3, 0)
            | _ => throw <| IO.userError s!"unexpected interpreter result for {repr i} {a} {b}"
          file.putStrLn s!"op{n} {a} {b} {status} {expected} {repr i}"
