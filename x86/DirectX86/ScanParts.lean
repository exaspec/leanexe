module

public import DirectX86.DecodeNative

/-! Split a kernel check of the final instruction scan at arbitrary
instruction boundaries. Compose the checks before materializing marks. -/

@[expose] public section

open X86 X86.Decode
namespace LeanExe.X86.Native

def recordStarts (marks : Array Bool) (xs : List Nat) : Array Bool :=
  xs.foldl (fun acc p => acc.setIfInBounds p true) marks

def checkStarts (code : ByteArray) (stop : Nat) : Nat → List Nat → Bool
  | pos, [] => pos == stop
  | pos, x :: xs =>
    let next := xs.headD stop
    pos == x && pos < code.size && pos < next &&
      scanOne (decode dialect) code pos == some next &&
      checkStarts code stop next xs

def ScanPart (code : ByteArray) (start stop : Nat) (xs : List Nat) : Prop :=
  ∀ fuel marks, walk code (fuel + xs.length) start marks =
    walk code fuel stop (recordStarts marks xs)

variable {code : ByteArray} {start mid stop : Nat} {xs ys : List Nat}

theorem checkStarts_ok (ok : checkStarts code stop start xs = true) :
    ScanPart code start stop xs := by
  induction xs generalizing start with
  | nil =>
    simp only [checkStarts, beq_iff_eq] at ok
    subst start
    intro fuel marks
    rfl
  | cons x xs ih =>
    simp only [checkStarts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl, room⟩, more⟩, step⟩, tail⟩ := ok
    intro fuel marks
    rw [List.length_cons, ← Nat.add_assoc, walk, ite_eq_right (Nat.ne_of_lt room), step]
    simp only [ite_eq_right (Nat.not_le_of_gt more)]
    exact ih tail fuel _

theorem ScanPart.append (l : ScanPart code start mid xs) (r : ScanPart code mid stop ys) :
    ScanPart code start stop (xs ++ ys) := by
  intro fuel marks
  rw [List.length_append, Nat.add_comm xs.length, ← Nat.add_assoc, l, r]
  simp only [recordStarts, List.foldl_append]

theorem ScanPart.boundaries (h : ScanPart code 0 stop xs) (endPos : stop = code.size)
    (enough : xs.length ≤ code.size) :
    Native.boundaries code = .ok (recordStarts (Array.replicate code.size false) xs) := by
  have eq := h (code.size - xs.length) (Array.replicate code.size false)
  rw [Nat.sub_add_cancel enough, endPos] at eq
  rw [Native.boundaries, eq]
  cases code.size - xs.length <;> rw [walk, ite_eq_left rfl]

#print axioms checkStarts_ok
#print axioms ScanPart.append
#print axioms ScanPart.boundaries

end LeanExe.X86.Native
