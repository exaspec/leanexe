module

public import DirectX86.Budget
public import DirectX86.ObjectFile
public import DirectX86.File

/-! Use every defined function entry in a reconstructed and linked object.
Imported functions have dispatch stubs in place of a frame. -/

@[expose] public section

namespace LeanExe.X86.Budget
open LeanExe.X86.Link

def checkAll (m : Wasm.Module) (o e : Disk) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some code =>
    (entries.toList.drop m.imports.length).all fun off =>
      let charge := e.read (code + off + 1) 4
      off + 17 ≤ o.length 1 && 24 ≤ charge && charge % 8 == 0 &&
        check charge (fileBytes (e.read (code + off) 17) 17)
  | _, _ => false

def Guarded (m : Wasm.Module) (o e : Disk) : Prop :=
  ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
    entries.size = m.imports.length + m.funcs.length ∧
    ∀ i, i < m.funcs.length → ∃ off, entries[m.imports.length + i]? = some off ∧
      off + 17 ≤ o.length 1 ∧
      let charge := e.read (code + off + 1) 4
      24 ≤ charge ∧ charge % 8 = 0 ∧ charge < 2^31 ∧
        Guards charge (fileBytes (e.read (code + off) 17) 17)

theorem guarded {src : ByteArray} {m : Wasm.Module} {o e : Disk} (files : Artifacts src m o e)
    (ok : checkAll m o e = true) : Guarded m o e := by
  obtain ⟨entries, _, table, length, _⟩ := files.layout
  obtain ⟨_, _, code, _, _, _, _, atCode, _⟩ := files.installed
  simp only [checkAll, table, atCode, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ok
  refine ⟨entries, code, table, atCode, length, fun i lt => ?_⟩
  have within : i < (entries.toList.drop m.imports.length).length := by
    rw [List.length_drop, Array.length_toList, length]
    omega
  have hit := List.getElem_mem (l := entries.toList.drop m.imports.length) within
  rw [List.getElem_drop, Array.getElem_toList] at hit
  obtain ⟨⟨⟨fits, minimum⟩, aligned⟩, valid⟩ := ok _ hit
  refine ⟨_, getElem?_pos _ _ (by omega), fits, minimum, aligned, ?_, guards valid⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1

#print axioms guarded

end LeanExe.X86.Budget
