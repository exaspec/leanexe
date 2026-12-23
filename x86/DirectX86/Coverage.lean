module

public import DirectX86.Object

/-! Decide whether the generic all-input call proofs cover every defined
function. This predicate is independent of any particular arguments or
machine state. It deliberately does not count program-specific proofs. -/

@[expose] public section

namespace LeanExe.X86.Native

def hasCallProof (m : Wasm.Module) (i : Nat) (fn : Wasm.Function) : Bool :=
  (selected m (m.imports.length + i) fn.numParams).isSome || (Slot.recognize fn).isSome

def covered (m : Wasm.Module) : Bool :=
  m.funcs.zipIdx.all fun (fn, i) => hasCallProof m i fn

/-- Restrict ordinary object compilation to modules with no host imports
and a generic execution proof for every function. Use the same code
generator, linker, validation and object writer. -/
def Object.compilePure (src : ByteArray) : Except String ByteArray := do
  let (m, image) ← fromWasm src
  if m.imports.isEmpty && covered m then
    return elf image.code (← describe m image)
  else
    throw "expected an import-free module with generic call proofs for all defined functions"

end LeanExe.X86.Native
