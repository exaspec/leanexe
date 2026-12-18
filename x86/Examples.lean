import DirectX86.Square
import DirectX86.Clamp
import DirectX86.NativeCheck
import Verified.Examples.WordCases
import LeanExe.Encoding

open Verified.Examples LeanExe.X86

def compareWasm (root : System.FilePath) (m : Wasm.Module) (name : String)
    (args : Array UInt64) (expected : Option (List (BitVec 8))) : IO Unit := do
  let wasm ← IO.ofExcept <| Wasm.Encoding.encode m
  IO.FS.writeBinFile (root / s!"{name}.wasm") wasm
  let actual ← IO.ofExcept <| fromWasm wasm name args
  unless some actual == expected do
    throw <| IO.userError s!"{name} produced different bytes after decoding"

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected an output directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  for x in words do
    checkELF (root / "sq.elf") s!"sq {x}" (Calls.sq x) (Square.elf x)
  compareWasm root Calls.compiled.module "sq" #[7] (Square.elf 7)
  IO.println s!"sq: {words.length} x86-64 cases passed"
  for (x, lo, hi) in selectCases do
    checkELF (root / "clamp.elf") s!"clamp {x} {lo} {hi}"
      (Select.clamp x lo hi) (Clamp.elf x lo hi)
  compareWasm root Select.compiled.module "clamp" #[7, 2, 6] (Clamp.elf 7 2 6)
  IO.println s!"clamp: {selectCases.length} x86-64 cases passed"
