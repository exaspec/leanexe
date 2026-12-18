module

public import DirectX86.Emit
public import LeanExe.Encoding.Decode

@[expose] public section

namespace LeanExe.X86

def writeELF (path : System.FilePath) (bytes : List (BitVec 8)) : IO Unit := do
  IO.FS.writeBinFile path (bytes.map UInt8.ofBitVec).toByteArray
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }

/-- Read a module in the subset supported by LeanExe's Wasm decoder.
Only the selected function is checked. Other functions can use instructions
outside the translator's subset. -/
def fromWasm (src : ByteArray) (name : String) (args : Array UInt64) :
    Except String (List (BitVec 8)) :=
  match Wasm.Encoding.decode src with
  | .error err => .error s!"Wasm decode error: {repr err}"
  | .ok m =>
    match m.findExport name with
    | none => .error s!"no function export named {name}"
    | some index =>
      match emit m index (fun i : Fin args.size => args[i]) with
      | none => .error s!"cannot emit {name} with {args.size} arguments: check the i64 signature, body and file size"
      | some bytes => .ok bytes

/-- Recover the exact module, function and emission equality needed by
the Linux proof from a successful invocation of the Wasm translator. -/
theorem fromWasm_emit {src name args bytes} (h : fromWasm src name args = .ok bytes) :
    ∃ m index, Wasm.Encoding.decode src = .ok m ∧ m.findExport name = some index ∧
      emit m index (fun i : Fin args.size => args[i]) = some bytes := by
  unfold fromWasm at h
  split at h <;> try contradiction
  rename_i m hm
  split at h <;> try contradiction
  rename_i index hi
  split at h <;> try contradiction
  rename_i bs hb
  cases h
  exact ⟨m, index, hm, hi, hb⟩

#print axioms fromWasm_emit

end LeanExe.X86
