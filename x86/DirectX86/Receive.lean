module

public import DirectX86.ImageRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}

def Clear (pol : Policy) (a : Builder) := ∀ i, a.code.size ≤ i → pol.keep i

theorem Span.clear (h : Span pol a b) (old : Clear pol a) : Clear pol b :=
  fun _ hi => old _ (Nat.le_trans h.grows hi)

theorem Slice.append (first : Slice im p xs) (rest : Slice im (p+xs.length) ys) :
    Slice im p (xs ++ ys) := by
  refine ⟨by rw [List.length_append, ← Nat.add_assoc]; exact rest.bound, ?_⟩
  intro i hi
  by_cases left : i < xs.length
  · rw [List.getElem?_append_left left, first.read i left]
  · have h := Nat.le_of_not_lt left
    rw [List.getElem?_append_right h]
    have eq : p+i = p+xs.length+(i-xs.length) := by omega
    rw [eq, rest.read _ (by rw [List.length_append] at hi; omega)]

theorem Suffix.chunk (later : Suffix pol b z im) (past : Complete a) (ok : Clear pol a)
    (code : b.code.data.toList = a.code.data.toList ++ xs ++ ys)
    (links : ∀ p l, (p,l) ∈ b.links → (p,l) ∈ a.links ∨ a.code.size+xs.length ≤ p) :
    Slice im a.code.size xs := by
  have size : b.code.size = a.code.size + xs.length + ys.length := by
    simpa [Nat.add_assoc] using congrArg List.length code
  refine ⟨Nat.le_trans (by omega) later.fits, ?_⟩
  intro j hj
  rw [later.bytes _ (by omega) (ok _ (by omega)) ?_, ← Array.getElem?_toList, code,
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  · simp
  · intro p l mem
    rcases links p l (by simpa using mem) with before|after
    · exact .inr (Nat.le_trans (past _ _ before) (Nat.le_add_right ..))
    · exact .inl (by omega)

theorem Suffix.raw (later : Suffix pol b z im) (past : Complete a) (ok : Clear pol a)
    (run : (Native.raw xs).run a = .ok ((), b)) :
    Slice im a.code.size xs ∧ b.code.size = a.code.size + xs.length := by
  cases run
  exact ⟨later.chunk past ok (ys := []) (by rw [List.append_nil]; rfl)
    (fun _ _ mem => .inl mem), length _ _⟩

structure Relative (z : Builder) (im : Image) (p : Nat) (xs : List UInt8) (l : Label) : Prop where
  opcode : Slice im p xs
  fits : p + xs.length + 4 ≤ im.code.size
  dest : ∃ q, z.labels[l]? = some (some q) ∧
    relativeTarget im.code (p + xs.length) = (q : Int) ∧
      Starts (im.code.data.toList.map UInt8.toBitVec) q

theorem Relative.toTarget (edge : Relative z im p xs l) (mark : z.labels[l]? = some (some q)) :
    relativeTarget im.code (p + xs.length) = (q : Int) ∧
      Starts (im.code.data.toList.map UInt8.toBitVec) q := by
  obtain ⟨_, label, rest⟩ := edge.dest
  rw [mark] at label
  cases label
  exact rest

theorem Suffix.rel (later : Suffix pol b z im) (past : Complete a) (ok : Clear pol a)
    (run : (Native.rel xs l).run a = .ok ((), b)) :
    Relative z im a.code.size xs l ∧ b.code.size = a.code.size + xs.length + 4 := by
  rw [relative_eq] at run
  cases run
  have link : (a.code.size + xs.length, l) ∈ (relative a xs l).links := by
    simp only [relative, length, Array.mem_push, or_true]
  obtain ⟨q, mark, fit, eq, start⟩ := later.fixes link
  refine ⟨⟨?_, fit, q, mark, eq, start⟩, by simp only [relative, length]; rfl⟩
  refine later.chunk past ok (ys := [0,0,0,0]) rfl ?_
  intro p k mem
  simp only [relative, length, Array.mem_push, Prod.mk.injEq] at mem
  exact mem.imp id fun h => Nat.le_of_eq h.1.symm

#print axioms Suffix.raw
#print axioms Suffix.rel

end LeanExe.X86.Native.Interval
