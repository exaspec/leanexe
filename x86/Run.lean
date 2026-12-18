import DirectX86.Driver
import LeanExe.Encoding
import DirectX86.Poly
import Verified.Examples.WordCases

/-! Emit a separate, freestanding Linux ELF per argument triple. Compare
the signed decimal on stdout to the word computed by native Lean. -/

open Verified.Examples LeanExe.X86.Poly

def checkCase (path : System.FilePath) (a b c : UInt64) : IO Unit := do
  let some bytes := elf a b c
    | throw <| IO.userError s!"could not compile poly {a} {b} {c}"
  LeanExe.X86.writeELF path bytes
  let child ← IO.Process.output { cmd := path.toString }
  let expected := Poly.poly a b c
  let some value := child.stdout.trimAscii.toString.toInt?
    | throw <| IO.userError s!"invalid output for poly {a} {b} {c}, exit {child.exitCode}"
  unless child.exitCode == 0 && child.stderr.isEmpty && child.stdout == s!"{value}\n" &&
      -(2 ^ 63) ≤ value && value < 2 ^ 63 && (Int64.ofInt value).toUInt64 == expected do
    throw <| IO.userError s!"poly {a} {b} {c} expected word {expected}, got {repr child.stdout}, exit {child.exitCode}"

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
