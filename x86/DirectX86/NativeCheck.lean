module

public import DirectX86.Driver

@[expose] public section

namespace LeanExe.X86

/-- Check the complete signed line and exit status, then reinterpret it
as the Wasm word. Reject whitespace, extra lines and out-of-range results. -/
def checkELF (path : System.FilePath) (label : String) (expected : UInt64)
    (candidate : Option (List (BitVec 8))) : IO Unit := do
  let some bytes := candidate | throw <| IO.userError s!"could not compile {label}"
  writeELF path bytes
  let child ← IO.Process.output { cmd := path.toString }
  let some value := child.stdout.trimAscii.toString.toInt?
    | throw <| IO.userError s!"invalid output for {label}, exit {child.exitCode}"
  unless child.exitCode == 0 && child.stderr.isEmpty && child.stdout == s!"{value}\n" &&
      -(2 ^ 63) ≤ value && value < 2 ^ 63 && (Int64.ofInt value).toUInt64 == expected do
    throw <| IO.userError s!"{label} expected word {expected}, got {repr child.stdout}, exit {child.exitCode}"

end LeanExe.X86
