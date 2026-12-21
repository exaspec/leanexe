module

public import DirectX86.ScanSlices

@[expose] public section

namespace LeanExe.X86.Native

/-- A nonempty instruction whose last byte completes the Rattle parse. -/
structure Row where
  bytes : List UInt8
  size : 0 < bytes.length
  parsed : acceptSlice (_root_.X86.decode dialect) bytes = true

def bitsOf (size bits : Nat) : Array Bool :=
  ((List.range size).map bits.testBit).toArray

namespace Row

def offsets : Nat → List Row → List Nat
  | _, [] => []
  | i, r :: rs => i :: offsets (i + r.bytes.length) rs

theorem length_offsets (i : Nat) (rows : List Row) :
    (offsets i rows).length = rows.length := by
  induction rows generalizing i with
  | nil => rfl
  | cons _ _ ih => simp only [offsets, List.length_cons, ih]

theorem scan {code : ByteArray} {rows : List Row} {i : Nat}
    (bytes : code.data.toList.drop i = rows.flatMap Row.bytes) (le : i ≤ code.size) :
    ScanPart code i code.size (offsets i rows) := by
  induction rows generalizing i with
  | nil =>
    have size := congrArg List.length bytes
    simp only [List.length_drop, Array.length_toList, List.flatMap_nil, List.length_nil] at size
    have eq : i = code.size := by change i ≤ code.data.size at le; change i = code.data.size; omega
    rw [eq]
    intro fuel marks
    rfl
  | cons r rs ih =>
    rw [List.flatMap_cons] at bytes
    have size := congrArg List.length bytes
    simp only [List.length_drop, Array.length_toList, List.length_append] at size
    have next : i + r.bytes.length ≤ code.size := by
      have := r.size
      change i + r.bytes.length ≤ code.data.size
      omega
    have lt := Nat.lt_add_of_pos_right (n := i) r.size
    have rest := congrArg (List.drop r.bytes.length) bytes
    rw [List.drop_drop, List.drop_left] at rest
    have parsed := acceptSlice_sound r.parsed bytes
    intro fuel marks
    rw [offsets, List.length_cons, ← Nat.add_assoc, walk,
      ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt next)), parsed]
    simp only [ite_eq_right (Nat.not_le_of_gt lt)]
    exact ih rest next fuel _

def mask : List Row → Nat
  | [] => 0
  | r :: rs => 2 ^ r.bytes.length * mask rs + 1

theorem mem_offsets (rows : List Row) (start i : Nat) :
    i ∈ offsets start rows ↔ start ≤ i ∧ (mask rows).testBit (i - start) = true := by
  induction rows generalizing start with
  | nil => simp [offsets, mask]
  | cons r rs ih =>
    have big : 1 < 2 ^ r.bytes.length := Nat.one_lt_pow (Nat.ne_of_gt r.size) (by decide)
    rw [offsets, List.mem_cons, ih, mask, Nat.testBit_two_pow_mul_add _ big]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · have positive := r.size
      have past : start + r.bytes.length ≤ i := by omega
      simp only [Nat.sub_sub, past, Nat.le_trans (Nat.le_add_right _ _) past,
        true_and, or_iff_right (show i ≠ start by omega)]

theorem length_le (rows : List Row) : rows.length ≤ (rows.flatMap bytes).length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := r.size
    omega

theorem size_recordStarts (a : Array Bool) (xs : List Nat) :
    (recordStarts a xs).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change (recordStarts (a.setIfInBounds x true) xs).size = _
    rw [ih, Array.size_setIfInBounds]

theorem marked_recordStarts {a : Array Bool} {xs : List Nat} {i : Nat} (hi : i < a.size) :
    (recordStarts a xs)[i]? = some true ↔ i ∈ xs ∨ a[i]? = some true := by
  induction xs generalizing a with
  | nil => simp [recordStarts]
  | cons x xs ih =>
    change (recordStarts (a.setIfInBounds x true) xs)[i]? = some true ↔ _
    rw [ih (by simpa using hi)]
    by_cases h : x = i
    · subst x
      simp [Array.getElem?_setIfInBounds_self_of_lt hi]
    · simp [Array.getElem?_setIfInBounds_ne h, Ne.symm h]

theorem boundaries_eq {code : ByteArray} {rows : List Row} {n bits : Nat}
    (bytes : code.data.toList = rows.flatMap Row.bytes)
    (size : code.size = n) (packed : mask rows = bits) :
    (boundaries code).toOption.map Array.toList = some (bitsOf n bits).toList := by
  subst n bits
  have part := scan (i := 0) (List.drop_zero.symm.trans bytes) (Nat.zero_le _)
  have enough : rows.length ≤ code.size := by
    have h := length_le rows
    rwa [← bytes, Array.length_toList] at h
  rw [part.boundaries rfl (by rwa [length_offsets])]
  apply congrArg (fun a : Array Bool => some a.toList)
  apply Array.ext
  · rw [size_recordStarts]
    simp [bitsOf]
  intro i hi hj
  have room : i < (Array.replicate code.size false).size := by rwa [size_recordStarts] at hi
  have fact := marked_recordStarts (xs := offsets 0 rows) room
  rw [mem_offsets, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem room,
    Array.getElem_replicate] at fact
  simp only [Option.some.injEq, Bool.false_eq_true, or_false, Nat.zero_le, true_and,
    Nat.sub_zero] at fact
  simpa [bitsOf] using Bool.eq_iff_iff.mpr fact

#print axioms boundaries_eq

end Row
end LeanExe.X86.Native
