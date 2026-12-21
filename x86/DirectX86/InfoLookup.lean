module

public import DirectX86.InfoInstance

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm

def functionIndex (exports : List Export) (name : Bytes) : Option Nat := do
  let e ← exports.find? (·.name = name)
  if e.kind = 0 then some e.index else none

private def indexOf (keys : List ExportKey) (name : String) : Option Nat := do
  let key ← keys.find? (·.1 = name)
  if key.2.1 = 0 then some key.2.2 else none

private theorem same_name (x y : String) :
    x.toUTF8.data.toList = y.toUTF8.data.toList ↔ x = y := by
  refine ⟨fun eq => ?_, by rintro rfl; rfl⟩
  have bytes : x.toUTF8 = y.toUTF8 := ByteArray.ext (Array.toList_inj.mp eq)
  have h := congrArg String.fromUTF8? bytes
  simpa only [Encoding.Decoder.fromUTF8?_toUTF8, Option.some.injEq] using h

variable {m : Wasm.Module} {im : Image} {c : Contents}

private theorem index_eq {keys : List ExportKey} {exports : List Export}
    (spec : List.Forall₂ (Names m) keys exports) (name : String) :
    functionIndex exports name.toUTF8.data.toList = indexOf keys name := by
  induction spec with
  | nil => rfl
  | @cons key _ e _ good _ ih =>
    obtain ⟨n, k, i, _⟩ := good
    unfold functionIndex indexOf at *
    simp only [List.find?_cons, n, same_name]
    split
    · simp [k, i]
    · exact ih

private theorem non_functions (keys : List ExportKey) (name : String)
    (valid : ∀ key ∈ keys, key.2.1 ≠ 0) : indexOf keys name = none := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    have rest := ih fun k hk => valid k (List.mem_cons_of_mem _ hk)
    unfold indexOf at rest ⊢
    rw [List.find?_cons]
    split
    · simp [valid _ List.mem_cons_self]
    · exact rest

private theorem first_function (fs : List Wasm.Export) (keys : List ExportKey) (name : String)
    (other : indexOf keys name = none) :
    indexOf (fs.map (fun e => (e.name, 0, e.funcIdx)) ++ keys) name =
      (fs.find? (·.name = name)).map (·.funcIdx) := by
  induction fs with
  | nil => exact other
  | cons f fs ih =>
    unfold indexOf at ih ⊢
    simp only [List.map_cons, List.cons_append, List.find?_cons]
    cases decide (f.name = name)
    · exact ih
    · rfl

theorem Describes.exported (h : Describes m im c) (name : String) :
    functionIndex c.exports name.toUTF8.data.toList = m.findExport name := by
  rw [index_eq h.exports, exportKeys, List.append_assoc, List.append_assoc]
  apply first_function
  apply non_functions
  intro key mem
  simp only [List.mem_append, List.mem_map] at mem
  rcases mem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem Describes.function (h : Describes m im c) {idx : Nat}
    (bound : idx < m.imports.length + m.funcs.length) :
    ∃ f, c.functions[idx]? = some f ∧ Identifies m im idx f := by
  apply lookup h.functions
  exact List.getElem?_range (by omega)

theorem Describes.find (h : Describes m im c) (v : Encoding.Spec.Validity.Module m)
    {name : String} {idx : Nat} (hit : m.findExport name = some idx) :
    functionIndex c.exports name.toUTF8.data.toList = some idx ∧
      ∃ f, c.functions[idx]? = some f ∧ Identifies m im idx f := by
  refine ⟨(h.exported name).trans hit, h.function ?_⟩
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact v.functionExports _ (List.mem_of_find?_eq_some found)

#print axioms Describes.find

end LeanExe.X86.Native.Object.Info
