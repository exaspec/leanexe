module

public import DirectX86.Artifact
public import DirectX86.Return

/-! Locate selected register bodies in successful object compilations.
The parameter loads, stack reservation and caller are outside the interval. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Runtime Wasm _root_.X86.Demo

def ContainsBody (entries : Array Nat) (text : List UInt8)
    (index : Nat) (fn : Function) (t : Tree fn.numParams) : Prop :=
  ∃ entry skip, entries[index]? = some entry ∧ bodyOffset fn = some skip ∧
    let pos := entry + skip
    let next := entries[index+1]?.getD text.length
    pos + (assemble t.code).length ≤ next ∧ next ≤ text.length ∧
    ((text.drop pos).take (assemble t.code).length).map UInt8.toBitVec = assemble t.code

theorem Image.contains_body {image : Image} {idx : Nat} {fn : Function} {t : Tree fn.numParams}
    (ok : image.bodyOK idx fn t = true) :
    ContainsBody image.entries image.code.data.toList idx fn t := by
  unfold Image.bodyOK at ok
  split at ok
  next entry skip atEntry atBody =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left,
      bodyBytes, List.length_map] at ok
    refine ⟨entry, skip, atEntry, atBody, ok.1.1, ok.1.2, ?_⟩
    rw [ok.2, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  next => contradiction

/-- Select a function by its source index and signature. For every actual
argument tuple the register code in this ELF slice and the source Wasm
function return the same word. The native result is a continuation rule
starting after the incoming argument loads and ending before the store. -/
theorem Object.compiled_body {src obj : ByteArray} {m : Module}
    (hd : Encoding.decode src = .ok m) (hc : compileObject src = .ok obj)
    {i : Nat} {fn : Function} (atFn : m.funcs[i]? = some fn) {t : Tree fn.numParams}
    (sel : selected m (m.imports.length + i) fn.numParams = some t) :
    ∃ image, compile m = .ok image ∧
      ContainsBody image.entries ((obj.data.toList.drop 64).take image.code.size)
        (m.imports.length + i) fn t ∧
      ∃ extra : Nat, ∀ args : Fin fn.numParams → UInt64, ∃ y : UInt64,
        Runtime.Computes t.code args y ∧
        ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel + extra + 1) m (m.imports.length + i) st (params args).reverse env =
            .Success [.i64 y] st := by
  obtain ⟨image, _, hi, _, _, textEq, _⟩ := compiled_payload hd hc
  have ok := (compile_checks hi).2 (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  simp only [Image.functionOK, sel] at ok
  obtain ⟨_, _, extra, correct⟩ := selected_correct sel
  refine ⟨image, hi, textEq.symm ▸ Image.contains_body ok, extra, fun args => ?_⟩
  obtain ⟨y, native, _, wasm⟩ := correct args
  exact ⟨y, native, wasm⟩

#print axioms Object.compiled_body

end LeanExe.X86.Native
