import Verified.Examples.Literals
import Verified.Memory.Pack
import LeanExe.A64.Gen
import LeanExe.M7.Gen
import LeanExe.M7.Div

/-! Lower the in-memory result without encoding or decoding a Wasm file.
These smoke checks exercise code generation. They do not execute machine
code or supply the image-specific correctness and layout proofs. -/

open Verified.Memory

def main : IO Unit := do
  let m ← IO.ofExcept (packLoop Verified.Examples.Literals.compiled.module "loop")
  let entry ← IO.ofExcept (leaf m 0)
  unless m.memory.isNone && m.globals.isEmpty && m.funcs.length == 1 do
    throw (IO.userError "expected one function without linear memory or globals")

  let area ← IO.ofExcept (LeanExe.M7.areaOf m [(0, entry.fn)] 0x20000000)
  unless area.isNone do throw (IO.userError "unexpected M7 memory area")
  let m7 ← IO.ofExcept (LeanExe.M7.genProgram m 0 [] 0x08001000 0x20000000
    0x40000000 LeanExe.M7.udivmod64)

  let adapted := entry.areaOutput "loop"
  let a64 ← IO.ofExcept (LeanExe.A64.genProgram adapted 0 [4096] 0x09000000
    0x40080000 65536 1 .word)
  unless !m7.isEmpty && !a64.isEmpty do throw (IO.userError "empty machine program")
  IO.println s!"Packed loop generated {m7.length} M7 and {a64.length} AArch64 instructions."
