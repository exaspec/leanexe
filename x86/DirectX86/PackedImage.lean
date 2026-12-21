module

public import DirectX86.PackedPass
public import DirectX86.DiskTable
public import DirectX86.DiskAccess
public meta import DirectX86.PackedPass

@[expose] public section

namespace LeanExe.X86.Native.Packed
open LeanExe.X86.Link

def draft (m : Wasm.Module) :=
  (build m).map fun r => (r.text.size, r.text.value, r.entries.toList,
    r.labels.toList, r.links.toList)

theorem compile_image {m : Wasm.Module} {o : Disk} {code : ByteArray} {entries : Array Nat}
    {marks : Array Bool} {labels : Array (Option Nat)} {links : Array (Nat × Label)}
    (text : o.text = code)
    (gen : draft m = some (o.length 1, o.read 64 (o.length 1), entries.toList,
      labels.toList, links.toList))
    (scan : (boundaries code).toOption.map Array.toList = some marks.toList)
    (targets : patchesOK code entries marks labels links = true)
    (calls : directCallsOK code marks entries = true)
    (valid : (checkImage m ⟨code, entries⟩).isOk = true) :
    compile m = .ok ⟨o.text, entries⟩ := by
  rw [text]
  apply compile_stages _ scan targets calls valid
  rw [draft, build_eq, Option.map_map] at gen
  obtain ⟨⟨bs, es, ls, ks⟩, built, eq⟩ := Option.map_eq_some_iff.mp gen
  simp only [Function.comp_apply, result, List.toList_toArray, Prod.mk.injEq] at eq
  obtain ⟨size, number, rfl, rfl, rfl⟩ := eq
  have bytes : bs = o.bytes 64 (o.length 1) := by
    apply Disk.agrees_bytes (b := ⟨⟨bs⟩⟩)
    simp only [Disk.agrees, ByteArray.size, Array.size, FileNat.natOfBytesPaired_eq,
      size, number, beq_self_eq_true, Bool.and_self]
  rw [built, ← text, Disk.text, List.toList_data_toByteArray, bytes]

#print axioms compile_image

open Lean Elab Command

private meta def emitSnapshot (id : Ident) (s : Snapshot) : CommandElabM Unit := do
  let (n, v, slots, labels, links) := s
  let ls : Array (TSyntax `term) ← labels.toArray.mapM fun
    | none => `(none)
    | some l => `(some $(quote l))
  let ks : Array (TSyntax `term) ← links.toArray.mapM fun (p, l) =>
    `(($(quote p), $(quote l)))
  elabCommand (← `(private def $id : Snapshot :=
    ($(quote n), $(quote v), $(quote slots), [$[$ls],*], [$[$ks],*])))

private meta def checkPass (name source : Ident) (m : Wasm.Module) :
    CommandElabM (Ident × Ident) := do
  let state := fun (i : Nat) => mkIdent (name.getId.appendAfter s!"_builder_{i}")
  let result := fun (i : Nat) => mkIdent (name.getId.appendAfter s!"_through_{i}")
  let some firstState := through m 0 | throwError "cannot generate import stubs"
  emitSnapshot (state 0) firstState
  elabCommand (← `(private theorem $(result 0) :
      through $source 0 = some $(state 0) := by apply eq_of_beq; decide +kernel))
  let mut prev := firstState
  for i in [:m.funcs.length] do
    let some next := advance m i prev | throwError "cannot generate definition {i}"
    emitSnapshot (state (i+1)) next
    elabCommand (← `(private theorem $(result (i+1)) :
        through $source $(quote (i+1)) = some $(state (i+1)) :=
      through_succ $(result i) (by apply eq_of_beq; decide +kernel)))
    prev := next
  return (state m.funcs.length, result m.funcs.length)

meta def checkCompilation (name obj source : Ident) (m : Wasm.Module) : CommandElabM Unit := do
  let some (bytes, _, _, _) := generated m | throwError "cannot generate module"
  let ident := fun suffix => mkIdent (name.getId.appendAfter suffix)
  let code := ident "_text"
  let same := ident "_text_eq"
  let entries := ident "_entries"
  let marks := ident "_marks"
  let scan := ident "_scan"
  let labs := ident "_labels"
  let fixes := ident "_fixes"
  let (last, pass) ← checkPass name source m
  elabCommand (← `(private def $labs : Array (Option Nat) := (resume $last).labels))
  elabCommand (← `(private def $fixes : Array (Nat × Label) := (resume $last).links))
  let gen := ident "_generated"
  elabCommand (← `(private theorem $gen : draft $source =
      some (Disk.length $obj 1, Disk.read $obj 64 (Disk.length $obj 1),
        Array.toList $entries, Array.toList $labs, Array.toList $fixes) := by
    rw [draft, build_finish (m := $source) $pass]
    apply eq_of_beq
    decide +kernel))
  let targets := ident "_targets"
  elabCommand (← `(private theorem $targets :
      patchesOK $code $entries $marks $labs $fixes = true := by
    rw [← $same]
    generalize ho : $obj = o
    unfold patchesOK targetOK $marks:ident
    simp only [relativeTarget, Disk.text_size, Disk.at_text, Disk.marked_bits]
    subst o
    decide +kernel))
  let calls := ident "_calls"
  let cs : Array (TSyntax `term) := (candidateCalls ⟨⟨bytes⟩⟩).toArray.map fun n => quote n
  elabCommand (← `(private theorem $calls : directCallsOK $code $marks $entries = true := by
    refine directCalls_of_candidates (xs := [$[$cs],*]) (by apply eq_of_beq; decide +kernel) ?_
    rw [← $same]
    generalize ho : $obj = o
    unfold directOK $marks:ident
    simp only [afterCallOK, relativeTarget, readWord,
      Disk.text_size, Disk.at_text, Disk.extract_text, Disk.marked_bits]
    subst o
    decide +kernel))
  let valid := ident "_valid"
  elabCommand (← `(private theorem $valid : (checkImage $source ⟨$code, $entries⟩).isOk = true := by
    rw [← $same]
    unfold checkImage Image.importOK Image.functionOK
    simp only [Image.frameOK, Image.expressionOK,
      Image.bodyOK, Image.registerOK, readWord, Disk.text_size, Disk.at_text, Disk.extract_text]
    decide +kernel))
  elabCommand (← `(theorem $name : compile $source = .ok ⟨Disk.text $obj, $entries⟩ :=
    compile_image $same $gen $scan $targets $calls $valid))

end LeanExe.X86.Native.Packed
