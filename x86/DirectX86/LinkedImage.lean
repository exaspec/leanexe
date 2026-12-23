module

public import DirectX86.DiskAccess
public import DirectX86.DiskTable
public import DirectX86.BodyState

@[expose] public section

namespace LeanExe.X86.Link
open Native

def linkedImage (o e : Disk) : Native.Image :=
  ⟨(e.bytes ((locate o e .code).getD 0) (o.length 1)).toByteArray, o.entries.getD #[]⟩

variable {m : Wasm.Module} {o e : Disk} {src : ByteArray} {entries : Array Nat}

theorem Artifacts.linkedImage_eq (a : Artifacts src m o e) (table : o.entries = some entries) :
    linkedImage o e = ⟨o.text, entries⟩ := by
  obtain ⟨_, _, _, _, _, _, _, pos, _, same, _⟩ := a.installed
  rw [linkedImage, table, pos, Option.getD_some, Option.getD_some, ← same]
  rw [Disk.text, List.toList_data_toByteArray]

theorem Artifacts.linkedImage_of_compile (a : Artifacts src m o e) (fits : o.size < 2^64)
    (ok : Object.compileObject src = .ok o.contents) :
    compile m = .ok (linkedImage o e) ∧
    ∃ pos data info, locate o e .code = some pos ∧ locate o e .info = some data ∧
      (linkedImage o e).code.data.toList = e.bytes pos (o.length 1) ∧
      Object.describe m (linkedImage o e) = .ok info ∧ info.data.toList = e.bytes data (o.length 2) := by
  obtain ⟨es, eq, built⟩ := (a.compile_iff fits).mp ok
  obtain ⟨other, info, code, data, table, desc, _, pos, infoPos, text, raw⟩ := a.installed
  have := Option.some.inj (table.symm.trans eq)
  subst other
  rw [a.linkedImage_eq eq]
  exact ⟨built, code, data, info, pos, infoPos, text, desc, raw⟩

theorem Disk.text_word (obj : Disk) (p : Nat) :
    readWord obj.text p =
      (let b := fun i => ((if p+i < obj.length 1 then
        some (LeanExe.FileNat.byteAt obj.number (64+(p+i))) else none).getD 0).toNat
       b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3))) := by
  simp only [readWord, Disk.at_text]

theorem Disk.text_body (o : Disk) (entries : Array Nat) (off stop : Nat) :
    Execution.bodyCode ⟨o.text, entries⟩ off stop =
      (o.bytes (64+(off+38)) (min (stop-(off+59)) (o.length 1-(off+38)))).map UInt8.toBitVec := by
  simp only [Execution.bodyCode, Execution.chunk, Disk.text, List.toList_data_toByteArray, Disk.slice]

#print axioms Artifacts.linkedImage_of_compile

end LeanExe.X86.Link
