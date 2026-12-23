import DirectX86.Runtime
import Verified.Examples.Poly
import Verified.Examples.Calls
import Verified.Examples.Select
import Verified.Examples.WordCases
import LeanExe.Encoding

open Verified.Examples

def writeFunction (root : System.FilePath) (name : String) (m : Wasm.Module) : IO Unit := do
  let wasm ← IO.ofExcept (Wasm.Encoding.encode m)
  IO.FS.writeBinFile (root / s!"{name}.wasm") wasm
  let bytes ← IO.ofExcept (LeanExe.X86.Runtime.fromWasm wasm name)
  IO.FS.writeBinFile (root / s!"{name}.bin") (bytes.map UInt8.ofBitVec).toByteArray

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected an output directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  writeFunction root "poly" Poly.compiled.module
  writeFunction root "sq" Calls.compiled.module
  writeFunction root "sumSq" Calls.compiled.module
  writeFunction root "clamp" Select.compiled.module
  IO.FS.withFile (root / "functions.txt") .write fun file => do
    for (a, b, c) in polyCases do
      file.putStrLn s!"poly {a} {b} {c} {Poly.poly a b c}"
    for x in callWords do
      file.putStrLn s!"sq {x} 0 0 {Calls.sq x}"
    for (x, y, _) in callCases do
      file.putStrLn s!"sumSq {x} {y} 0 {Calls.sumSq x y}"
    for (x, lo, hi) in selectCases do
      file.putStrLn s!"clamp {x} {lo} {hi} {Select.clamp x lo hi}"
