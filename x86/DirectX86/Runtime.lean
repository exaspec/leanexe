module

public import DirectX86.Structured

@[expose] public section

open X86 X86.Demo X86.Gpr

namespace LeanExe.X86.Runtime

variable {n : Nat}

def lowerFunction (m : Wasm.Module) (index n : Nat) : Option (Tree n) :=
  if n ≤ 3 then
    match lowerCalls m index n with
    | some t => some (arithmetic t)
    | none => match lowerBranch m index n with
      | some d => some (decision d)
      | none => Structured.lower m index n
  else none

def ret : Instr := .branch (.ret .b64 0#16)

def functionBytes (t : Tree n) : List Byte := assemble (t.code ++ [ret])

def fromWasm (src : ByteArray) (name : String) : Except String (List Byte) := do
  let m ← (Wasm.Encoding.decode src).mapError fun e => s!"Wasm decode error: {repr e}"
  let some index := m.findExport name | throw s!"no function export named {name}"
  let some f := m.funcs[index]? | throw "invalid function index"
  let some t := lowerFunction m index f.numParams | throw s!"unsupported function {name}"
  return functionBytes t

end LeanExe.X86.Runtime
