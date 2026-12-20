module

public import DirectX86.ScanParts

/-! Replay the instruction parser against successive list slices.
The equivalence below avoids indexing a large byte array from the
beginning for every single byte during kernel reduction. -/

@[expose] public section

open X86 X86.Decode
namespace LeanExe.X86.Native

def acceptSlice : Parser Instr → List UInt8 → Bool
  | .ret _, [] => true
  | .next k, b :: bs => acceptSlice (k b.toBitVec) bs
  | _, _ => false

private theorem acceptSlice_sound {code : ByteArray} {parser : Parser Instr}
    {xs tail : List UInt8} {pos : Nat}
    (ok : acceptSlice parser xs = true) (bytes : code.data.toList.drop pos = xs ++ tail) :
    scanOne parser code pos = some (pos+xs.length) := by
  induction xs generalizing parser pos with
  | nil =>
    cases parser <;> simp [acceptSlice] at ok
    rfl
  | cons b xs ih =>
    cases parser <;> simp [acceptSlice] at ok
    rename_i k
    have head := congrArg (fun s => s[0]?) bytes
    simp only [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList, List.cons_append,
      List.getElem?_cons_zero] at head
    obtain ⟨lt, get⟩ := Array.getElem?_eq_some_iff.mp head
    have h : pos < code.size := lt
    have next := congrArg (List.drop 1) bytes
    simp only [List.drop_drop, List.cons_append, List.drop_succ_cons, List.drop_zero] at next
    have eq : code[pos] = b := get
    rw [scanOne, dite_eq_left h, eq, ih ok next, List.length_cons]
    congr 1
    omega

def checkSlices (stop : Nat) : List UInt8 → Nat → List Nat → Bool
  | _, pos, [] => pos == stop
  | bytes, pos, x :: xs =>
    let next := xs.headD stop
    let len := next - pos
    pos == x && pos < next && (bytes.take len).length == len &&
      acceptSlice (decode dialect) (bytes.take len) &&
      checkSlices stop (bytes.drop len) next xs

theorem checkSlices_ok {code : ByteArray} {start stop : Nat} {xs : List Nat}
    (ok : checkSlices stop (code.data.toList.drop start) start xs = true) :
    ScanPart code start stop xs := by
  apply checkStarts_ok
  induction xs generalizing start with
  | nil => exact ok
  | cons x xs ih =>
    simp only [checkSlices, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨eq, next⟩, len⟩, parsed⟩, tail⟩ := ok
    have scan := acceptSlice_sound (code := code) (pos := start) parsed
      (List.take_append_drop _ _).symm
    rw [len, Nat.add_sub_of_le (Nat.le_of_lt next)] at scan
    rw [List.drop_drop, Nat.add_sub_of_le (Nat.le_of_lt next)] at tail
    have room : start < code.size := by
      simp only [List.length_take, List.length_drop, Array.length_toList] at len
      change start < code.data.size
      omega
    simp only [checkStarts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨eq, room⟩, next⟩, scan⟩, ih tail⟩

#print axioms checkSlices_ok

end LeanExe.X86.Native
