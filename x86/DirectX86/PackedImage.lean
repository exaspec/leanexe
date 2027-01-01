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

namespace LabelTable

def tag : Option Nat → Nat
  | none => 0
  | some n => n+1

def value : List (Option Nat) → Nat
  | [] => 0
  | x :: xs => tag x + 2^64 * value xs

def read (value count i : Nat) : Option (Option Nat) :=
  if i < count then
    some (match value / (2^64)^i % 2^64 with
      | 0 => none
      | n+1 => some n)
  else none

private theorem drop_head {x r : Nat} (h : x < 2^64) :
    (x + 2^64 * r) / 2^64 = r := by
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add]

private theorem read_eq (xs : List (Option Nat))
    (fits : xs.all (fun x => decide (tag x < 2^64)) = true) (i : Nat) :
    xs[i]? = read (value xs) xs.length i := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons x xs ih =>
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp fits
    have bound : tag x < 2^64 := of_decide_eq_true h
    cases i with
    | zero =>
      simp only [read,value,List.length_cons,Nat.succ_pos,↓reduceIte,
        Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
      cases x <;> rfl
    | succ i =>
      rw [List.getElem?_cons_succ,ih rest,value]
      have shift : (tag x + 2^64 * value xs) / (2^64)^(i+1) =
          value xs / (2^64)^i := by
        rw [Nat.pow_succ (2^64) i, Nat.mul_comm ((2^64)^i), ← Nat.div_div_eq_div_mul,
          drop_head bound]
      simp only [read,List.length_cons,Nat.succ_lt_succ_iff,shift]

theorem get_eq (a : Array (Option Nat))
    (fits : a.toList.all (fun x => decide (tag x < 2^64)) = true) (i : Nat) :
    a[i]? = read (value a.toList) a.toList.length i := by
  rw [← Array.getElem?_toList,read_eq a.toList fits]

#print axioms get_eq

end LabelTable

def checkCallOffsets : List UInt8 → Nat → List Nat → Bool
  | [], _, xs => xs.isEmpty
  | b :: bs, i, xs =>
    if b == 0xe8 then
      match xs with
      | [] => false
      | j :: js => i == j && checkCallOffsets bs (j+1) js
    else checkCallOffsets bs (i+1) xs

private theorem checkCallOffsets_eq {bs : List UInt8} {xs : List Nat} {start : Nat}
    (ok : checkCallOffsets bs start xs = true) :
    ((bs.zipIdx start).filter fun pair => pair.1 == 0xe8).map Prod.snd = xs := by
  induction bs generalizing xs start with
  | nil => cases xs <;> first | rfl | contradiction
  | cons b bs ih =>
    rw [checkCallOffsets.eq_def] at ok
    rw [List.zipIdx_cons, List.filter_cons]
    by_cases hit : (b == 0xe8) = true
    · simp only [hit, ↓reduceIte] at ok ⊢
      cases xs with
      | nil => contradiction
      | cons j js =>
        obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
        obtain rfl := eq_of_beq eq
        exact congrArg (start :: ·) (ih rest)
    · simp only [hit] at ok ⊢
      exact ih ok

theorem candidateCalls_eq {code : ByteArray} {xs : List Nat}
    (ok : checkCallOffsets code.data.toList 0 xs = true) : candidateCalls code = xs :=
  checkCallOffsets_eq ok

#print axioms candidateCalls_eq

open Lean Elab Command

private meta def emitSnapshot (id : Ident) (s : Snapshot) : CommandElabM Unit := do
  let name := mkPrivateName (← getEnv) ((← getCurrNamespace) ++ id.getId)
  liftCoreM <| addDecl (.defnDecl
    { name, levelParams := [], type := mkConst ``Snapshot, value := toExpr s,
      hints := .regular 1, safety := .safe })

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
  let (last, pass) ← checkPass name source m
  let labs ← `((resume $last).labels)
  let fixes ← `((resume $last).links)
  let fits := ident "_labels_fit"
  elabCommand (← `(private theorem $fits :
      (Array.toList $labs).all (fun x => decide (LabelTable.tag x < 2^64)) = true := by
    decide +kernel))
  let gen := ident "_generated"
  elabCommand (← `(private theorem $gen : draft $source =
      some (Elf64.Disk.length $obj 1, Elf64.Disk.read $obj 64 (Elf64.Disk.length $obj 1),
        Array.toList $entries, Array.toList $labs, Array.toList $fixes) := by
    rw [draft, build_finish (m := $source) $pass]
    simp only [finish, link, ← Array.forIn_toList, bind_pure, LabelTable.get_eq _ $fits]
    apply eq_of_beq
    decide +kernel))
  let targets := ident "_targets"
  elabCommand (← `(private theorem $targets :
      patchesOK $code $entries $marks $labs $fixes = true := by
    rw [← $same]
    generalize ho : $obj = o
    unfold patchesOK targetOK $marks:ident
    simp only [← Array.all_toList, LabelTable.get_eq _ $fits, relativeTarget,
      Disk.text_size, Disk.at_text, Disk.marked_bits]
    subst o
    decide +kernel))
  let calls := ident "_calls"
  let cs : Array (TSyntax `term) := (candidateCalls ⟨⟨bytes⟩⟩).toArray.map fun n => quote n
  elabCommand (← `(private theorem $calls : directCallsOK $code $marks $entries = true := by
    refine directCalls_of_candidates (xs := [$[$cs],*]) (candidateCalls_eq (by decide +kernel)) ?_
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
