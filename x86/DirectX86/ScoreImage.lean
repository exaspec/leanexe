import DirectX86.ScoreLinks

/-! Check all three frames. Normalize extraction to list take/drop
before kernel evaluation, avoiding repeated array copies. -/

set_option Elab.async false

namespace LeanExe.X86.Score
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000

private def built : Image := ⟨obj.text, table⟩

private def choice (i : Nat) (f : Function) : Runtime.Tree f.numParams :=
  (Native.selected source i f.numParams).getD (.const 0)

private theorem assembled (i : Nat) (f : Function)
    (chosen : (Native.selected source i f.numParams).isSome = true)
    (depth : Native.peak (choice i f) = 5)
    (frame : built.frameOK i f 5 = true)
    (body : built.bodyOK i f (choice i f) = true)
    (register : built.registerOK i (choice i f) = true) :
    built.functionOK source (f, i) = true := by
  have plan : Native.selected source i f.numParams = some (choice i f) := by
    unfold choice
    cases sel : Native.selected source i f.numParams with
    | none => rw [sel] at chosen; contradiction
    | some t => rfl
  unfold Image.functionOK
  simp only [show source.imports.length = 0 from rfl, Nat.zero_add, plan, depth, frame,
    body, register, Bool.and_self]

private theorem raw : built.code.data.toList = obj.bytes 64 931 := by
  change ((obj.bytes 64 (obj.length 1)).toByteArray).data.toList = _
  rw [List.toList_data_toByteArray]
  rfl

private theorem size : built.code.size = 931 := by
  change built.code.data.size = _
  rw [← Array.length_toList, raw]
  simp [Disk.bytes]

private theorem score_choice : choice 2 score = tree := by
  change (Native.selected source 2 2).getD (.const 0) = tree
  rw [Score.selected]
  rfl

private theorem distance_entry : built.entries[0]? = some 0 := rfl
private theorem distance_end : built.entries[0+1]? = some 249 := rfl

private theorem distance_frame : built.frameOK 0 distance 5 = true := by
  simp only [Image.frameOK, size, readWord,
    ← Array.getElem?_toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem distance_body : built.bodyOK 0 distance (choice 0 distance) = true := by
  have skip : bodyOffset distance = some 77 := by decide +kernel
  simp only [Image.bodyOK, distance_entry, distance_end, skip, size, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem distance_register : built.registerOK 0 (choice 0 distance) = true := by
  simp only [Image.registerOK, distance_entry, distance_end, size, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem distance_ok : built.functionOK source (distance, 0) = true :=
  assembled 0 distance (by decide +kernel) (by decide +kernel)
    distance_frame distance_body distance_register

#print axioms distance_ok

private theorem increment_entry : built.entries[1]? = some 249 := rfl
private theorem increment_end : built.entries[1+1]? = some 522 := rfl

private theorem increment_frame : built.frameOK 1 increment 5 = true := by
  simp only [Image.frameOK, size, readWord,
    ← Array.getElem?_toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem increment_body : built.bodyOK 1 increment (choice 1 increment) = true := by
  have skip : bodyOffset increment = some 77 := by decide +kernel
  simp only [Image.bodyOK, increment_entry, increment_end, skip, size, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem increment_register : built.registerOK 1 (choice 1 increment) = true := by
  simp only [Image.registerOK, increment_entry, increment_end, size, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem increment_ok : built.functionOK source (increment, 1) = true :=
  assembled 1 increment (by decide +kernel) (by decide +kernel)
    increment_frame increment_body increment_register

#print axioms increment_ok

private theorem score_entry : built.entries[2]? = some 522 := rfl
private theorem score_end : built.entries[2+1]? = none := rfl

private theorem score_frame : built.frameOK 2 score 5 = true := by
  simp only [Image.frameOK, size, readWord,
    ← Array.getElem?_toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw]
  decide +kernel

private theorem score_body : built.bodyOK 2 score (choice 2 score) = true := by
  have skip : bodyOffset score = some 77 := by decide +kernel
  simp only [Image.bodyOK, score_entry, score_end, skip, size, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw, score_choice]
  decide +kernel

private theorem score_register : built.registerOK 2 (choice 2 score) = true := by
  simp only [Image.registerOK, score_entry, score_end, size, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, raw, score_choice]
  decide +kernel

private theorem score_ok : built.functionOK source (score, 2) = true :=
  assembled 2 score (by decide +kernel) (by decide +kernel)
    score_frame score_body score_register

#print axioms score_ok

private theorem valid : (checkImage source built).isOk = true := by
  have defs : source.funcs.zipIdx.all (built.functionOK source) = true := by
    change [(distance, 0), (increment, 1), (score, 2)].all (built.functionOK source) = true
    simp only [List.all_cons, distance_ok, increment_ok, score_ok, List.all_nil, Bool.and_self]
  rw [checkImage, defs]
  rfl

theorem image : compile source = .ok ⟨obj.text, table⟩ :=
  compile_stages draft scan patches calls valid

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms image
#print axioms exact_object

end LeanExe.X86.Score
