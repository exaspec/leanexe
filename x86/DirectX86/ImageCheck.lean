module

public import DirectX86.CompileStages
public import DirectX86.ObjectFile
public import DirectX86.InstructionRows
public import Lean
public meta import DirectX86.DecodeNative

@[expose] public section

namespace LeanExe.X86.Native

def Row.code (rows : List Row) : ByteArray := ⟨⟨rows.flatMap Row.bytes⟩⟩

theorem text_eq {obj : Link.Disk} {code : ByteArray}
    (eq : obj.agrees 64 (obj.length 1) code = true) : obj.text = code := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [Link.Disk.text, List.toList_data_toByteArray, Link.Disk.agrees_bytes eq]

def Row.checkText (obj : Link.Disk) : List (List Row) → Nat → Nat → Bool
  | [], _, len => len == 0
  | rs :: rest, off, len =>
    let b := code rs
    decide (b.size ≤ len) && obj.agrees off b.size b &&
      checkText obj rest (off + b.size) (len - b.size)

theorem Row.checkText_bytes {obj : Link.Disk} {parts : List (List Row)} {off len : Nat}
    (eq : checkText obj parts off len = true) :
    obj.bytes off len = parts.flatten.flatMap Row.bytes := by
  induction parts generalizing off len with
  | nil =>
    simp only [checkText, beq_iff_eq] at eq
    simp [eq, Link.Disk.bytes]
  | cons rs rest ih =>
    simp only [checkText, Bool.and_eq_true, decide_eq_true_eq] at eq
    rw [List.flatten_cons, List.flatMap_append, ← ih eq.2]
    have head := Link.Disk.agrees_bytes eq.1.2
    change rs.flatMap Row.bytes = _ at head
    rw [head, ← obj.split, Nat.add_sub_of_le eq.1.1]

theorem Row.checkText_eq {obj : Link.Disk} {parts : List (List Row)}
    (eq : checkText obj parts 64 (obj.length 1) = true) :
    obj.text = code parts.flatten := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [Link.Disk.text, List.toList_data_toByteArray, checkText_bytes eq]
  rfl

open Lean Elab Command

/-- The kernel checks the parse of each distinct instruction and the combined walk. -/
meta def checkDecoder (name obj : Ident) (code : ByteArray) (table : Array Nat) : CommandElabM Unit := do
  let .ok marks := boundaries code | throwError "cannot decode object text"
  let starts := (Array.range marks.size).filter fun i => marks[i]!
  if starts.isEmpty then throwError "expected a nonempty decoder walk"
  let ident := fun suffix => mkIdent (name.getId.appendAfter suffix)
  let bits := starts.foldl (fun (x : Nat) i => x ||| (1 <<< i)) 0
  let entries := ident "_entries"
  let tableEq := ident "_entries_eq"
  let es : Array (TSyntax `term) := table.map fun n => quote n
  elabCommand (← `(def $entries : Array Nat := #[$[$es],*]))
  elabCommand (← `(theorem $tableEq : Link.Disk.entries $obj = some $entries := by decide +kernel))
  let mask := ident "_marks"
  let text := ident "_text"
  elabCommand (← `(def $mask : Array Bool :=
    bitsOf $(quote code.size) $(quote bits)))
  let mut pool : Std.HashMap (List UInt8) Ident := {}
  let mut rows : Array (TSyntax `term) := #[]
  for h : i in [:starts.size] do
    let pos := starts[i]
    let stop := (starts[i+1]?).getD code.size
    let bs := (code.extract pos stop).data.toList
    if let some row := pool[bs]? then
      rows := rows.push row
    else
      let row := ident s!"_insn_{pos}"
      let ns : Array (TSyntax `term) := bs.toArray.map fun v => quote v.toNat
      elabCommand (← `(private def $row : Row :=
        ⟨[$[$ns],*], by decide +kernel, by decide +kernel⟩))
      pool := pool.insert bs row
      rows := rows.push row
  let parts := ident "_parts"
  let mut groups : Array (TSyntax `term) := #[]
  for i in [0:rows.size:1024] do
    let group := rows.extract i (i + 1024)
    groups := groups.push (← `([$[$group],*]))
  elabCommand (← `(private def $parts : List (List Row) := [$[$groups],*]))
  let seq := ident "_rows"
  elabCommand (← `(private def $seq : List Row := List.flatten $parts))
  elabCommand (← `(def $text := Row.code $seq))
  let same := ident "_text_eq"
  elabCommand (← `(theorem $same : Link.Disk.text $obj = $text :=
    Row.checkText_eq (parts := $parts) (by decide +kernel)))
  let scan := ident "_scan"
  elabCommand (← `(theorem $scan :
      (boundaries $text).toOption.map Array.toList = some (Array.toList $mask) :=
    Row.boundaries_eq (rows := $seq) rfl
      ((congrArg ByteArray.size (Eq.symm $same)).trans
        ((Link.Disk.text_size $obj).trans (by decide +kernel)))
      (by decide +kernel)))

end LeanExe.X86.Native
