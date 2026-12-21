module

public import DirectX86.ScanSlices

@[expose] public section

namespace LeanExe.X86.Native

/-- A nonempty instruction whose last byte completes the Rattle parse. -/
structure Row where
  bytes : List UInt8
  size : 0 < bytes.length
  parsed : acceptSlice (_root_.X86.decode dialect) bytes = true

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

def starts (marks : Array Bool) : List Nat :=
  (marks.toList.zipIdx.filter (·.1)).map Prod.snd

theorem mem_starts {marks : Array Bool} {i : Nat} :
    i ∈ starts marks ↔ marks[i]? = some true := by
  simp only [starts, List.mem_map, List.mem_filter, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
    Array.getElem?_toList]
  constructor
  · rintro ⟨_, _, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨true, i, ⟨h, rfl⟩, rfl⟩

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

theorem record_eq {marks : Array Bool} {xs : List Nat} {n : Nat}
    (size : marks.size = n) (ok : starts marks = xs) :
    recordStarts (Array.replicate n false) xs = marks := by
  subst xs
  apply Array.ext
  · rw [size_recordStarts, Array.size_replicate, size]
  intro i hi hj
  have room : i < (Array.replicate n false).size := by rwa [size_recordStarts] at hi
  have fact := marked_recordStarts (xs := starts marks) room
  rw [mem_starts, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj,
    Array.getElem?_eq_getElem room, Array.getElem_replicate] at fact
  simp only [Option.some.injEq, Bool.false_eq_true, or_false] at fact
  exact Bool.eq_iff_iff.mpr fact

theorem boundaries_eq {code : ByteArray} {rows : List Row} {marks : Array Bool}
    (bytes : code.data.toList = rows.flatMap Row.bytes) (size : marks.size = code.size)
    (ok : starts marks = offsets 0 rows) (enough : rows.length ≤ code.size) :
    (boundaries code).toOption.map Array.toList = some marks.toList := by
  have part := scan (i := 0) (List.drop_zero.symm.trans bytes) (Nat.zero_le _)
  rw [part.boundaries rfl (by rwa [length_offsets]), record_eq size ok]
  rfl

#print axioms boundaries_eq

end Row
end LeanExe.X86.Native
