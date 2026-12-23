import DirectX86.Square
import DirectX86.SumSq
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
  for x in callWords do
    checkELF (root / "sq.elf") s!"sq {x}" (Calls.sq x) (Square.elf x)
  compareWasm root Calls.compiled.module "sq" #[7] (Square.elf 7)
  checkELF (root / "sq.elf") "sq example" (Calls.sq 7) (Square.elf 7)
  IO.println s!"sq: {callWords.length} x86-64 cases passed"
  for (x, y, _) in callCases do
    checkELF (root / "sumSq.elf") s!"sumSq {x} {y}" (Calls.sumSq x y) (SumSq.elf x y)
  compareWasm root Calls.compiled.module "sumSq" #[3, 4] (SumSq.elf 3 4)
  checkELF (root / "sumSq.elf") "sumSq example" (Calls.sumSq 3 4) (SumSq.elf 3 4)
  IO.println s!"sumSq: {callCases.length} x86-64 cases passed"
  for (x, lo, hi) in selectCases do
    checkELF (root / "clamp.elf") s!"clamp {x} {lo} {hi}"
      (Select.clamp x lo hi) (Clamp.elf x lo hi)
  compareWasm root Select.compiled.module "clamp" #[7, 2, 6] (Clamp.elf 7 2 6)
  checkELF (root / "clamp.elf") "clamp example" (Select.clamp 7 2 6) (Clamp.elf 7 2 6)
  IO.println s!"clamp: {selectCases.length} x86-64 cases passed"
