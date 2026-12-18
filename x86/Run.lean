import DirectX86.NativeCheck
import LeanExe.Encoding
import DirectX86.Poly
import Verified.Examples.WordCases

/-! Emit a separate, freestanding Linux ELF per argument triple. Compare
the signed decimal on stdout to the word computed by native Lean. -/

open Verified.Examples LeanExe.X86.Poly

def checkCase (path : System.FilePath) (a b c : UInt64) : IO Unit :=
  LeanExe.X86.checkELF path s!"poly {a} {b} {c}" (Poly.poly a b c) (elf a b c)

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected an output directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  let wasm ← IO.ofExcept <| Wasm.Encoding.encode Poly.compiled.module
  IO.FS.writeBinFile (root / "poly.wasm") wasm
  for (a, b, c) in polyCases do
    checkCase (root / "case.elf") a b c
  -- The magnitude of Int64.minValue does not fit in a positive Int64.
  checkCase (root / "case.elf") 1 0x8000000000000007 0
  -- Keep the wrapping case for the file theorem.
  checkCase (root / "poly.elf") 0 0 0
  IO.println s!"poly: {polyCases.length} shared x86-64 cases and the signed minimum passed"
