module

public import DirectX86.Backend
public import DirectX86.DiskTable

/-! From the compiler result and the linker certificate to the actual
executable. Recover the code and extent via the ELF section table.
The entries in the conclusion are the ones returned by the compiler. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.X86.Native

def LinkedContracts (m : Wasm.Module) (o e : Disk) (requireAll : Bool) : Prop :=
  ∃ entries code, locate o e .code = some code ∧ compile m = .ok ⟨o.text, entries⟩ ∧
    o.entries = some entries ∧ entries.toList.Pairwise (· < ·) ∧
    IndexedFixups m 4096 ⟨o.text, entries⟩ ∧
    e.bytes code (o.length 1) = o.text.data.toList ∧
    (∃ data info, locate o e .info = some data ∧
      Object.describe m ⟨o.text, entries⟩ = .ok info ∧ e.bytes data (o.length 2) = info.data.toList) ∧
    (requireAll = true → m.imports = []) ∧
    (∀ i, i < m.imports.length → entries[i]? = some (22*i) ∧
      Dispatch.Handles i ((((e.bytes code (o.length 1)).drop (22*i)).take 22).map UInt8.toBitVec)) ∧
    ∀ i fn, m.funcs[i]? = some fn →
      FunctionContract m ⟨o.text, entries⟩ e code i fn (requireAll || hasCallProof m i fn)

variable {src : ByteArray} {m : Wasm.Module} {o e : Disk}

theorem Artifacts.install_contracts {requireAll : Bool}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (contracts : Object.Contracts src o.contents requireAll) :
    LinkedContracts m o e requireAll := by
  obtain ⟨mod, ⟨text, entries⟩, info, decoded, image, described, object, pure, payload, _, imports, run⟩ :=
    contracts
  rw [files.decoded] at decoded
  cases decoded
  obtain ⟨textEq, table, sorted, _⟩ := files.layout.recover fits image described object
  subst text
  obtain ⟨_, description, code, data, found, desc, _, loc, descLoc, same, descBytes⟩ :=
    files.installed
  rw [table] at found
  cases found
  rw [described] at desc
  cases desc
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  refine ⟨entries, code, loc, image, table, sorted, compile_entries image, same.symm,
    ⟨data, info, descLoc, described, descBytes.symm⟩, pure, ?_, ?_⟩
  · intro i lt
    obtain ⟨entry, dispatch⟩ := imports i lt
    refine ⟨entry, ?_⟩
    rw [payload] at dispatch
    rw [← same]
    exact dispatch
  · apply run e code
    rw [payload]
    change e.bytes code o.text.size = o.text.data.toList
    rw [len, same]

theorem Artifacts.ordinary (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileObject src = .ok o.contents) :
    LinkedContracts m o e false :=
  files.install_contracts fits (Object.compiled_contracts compiled)

theorem Artifacts.pure (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compilePure src = .ok o.contents) :
    LinkedContracts m o e true :=
  files.install_contracts fits (Object.compilePure_correct compiled).2

#print axioms Artifacts.install_contracts
#print axioms Artifacts.ordinary
#print axioms Artifacts.pure

end LeanExe.X86.Link
