module

public import DirectX86.InfoLinked

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm

variable {m : Wasm.Module} {im : Image} {c : Contents} {name : String} {idx : Nat}

private theorem first {es : List Wasm.Export}
    (unique : (es.map Wasm.Export.name).Nodup)
    (present : (⟨name,idx⟩ : Wasm.Export) ∈ es) :
    es.find? (·.name = name) = some ⟨name,idx⟩ := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.find?_cons]
    rcases List.mem_cons.mp present with rfl | mem
    · simp
    have ne : a.name ≠ name := by
      intro eq
      exact unique.1 (List.mem_map.mpr ⟨_,mem,eq.symm⟩)
    simpa only [ne, decide_false, Bool.false_eq_true, ↓reduceIte] using ih unique.2 mem

theorem Program.lookup (p : Program m im c) (closed : m.imports = [])
    (present : (⟨name,idx⟩ : Wasm.Export) ∈ m.exports) :
    functionIndex c.exports name.toUTF8.data.toList = some idx ∧
    ∃ fn f, m.funcs[idx]? = some fn ∧ c.functions[idx]? = some f ∧ Identifies m im idx f := by
  have names := p.valid.distinctExports
  simp only [Encoding.Spec.exports,List.map_append,List.map_map] at names
  have unique := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp names).1).1).1
  have hit : m.findExport name = some idx := by
    unfold Module.findExport
    rw [first unique present]
    rfl
  obtain ⟨found,f,row,abi⟩ := p.desc.find p.valid hit
  have bound := p.valid.functionExports _ present
  have lt : idx < m.funcs.length := by simpa only [closed,List.length_nil,Nat.zero_add] using bound
  exact ⟨found,_,f,List.getElem?_eq_getElem lt,row,abi⟩

#print axioms Program.lookup

end LeanExe.X86.Native.Object.Info
