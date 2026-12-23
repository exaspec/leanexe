module

public import DirectX86.FunctionSpan
public import DirectX86.ObjectProof

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

def Complete (a : Builder) : Prop := ∀ p l, (p,l) ∈ a.links → p+4 ≤ a.code.size

structure Suffix (pol : Policy) (a z : Builder) (im : Image) : Prop where
  fits : a.code.size ≤ im.code.size
  marks : ∀ {l p : Nat}, a.labels[l]? = some (some p) → z.labels[l]? = some (some p)
  fixes : ∀ {p l}, (p,l) ∈ a.links → ∃ pos, z.labels[l]? = some (some pos) ∧
    p + 4 ≤ im.code.size ∧ relativeTarget im.code p = (pos : Int) ∧
    Starts (im.code.data.toList.map UInt8.toBitVec) pos
  bytes : ∀ i, i < a.code.size → pol.keep i → Unlinked a.links.toList i →
    im.code.data[i]? = a.code.data[i]?

structure Slice (im : Image) (p : Nat) (xs : List UInt8) : Prop where
  bound : p + xs.length ≤ im.code.size
  read : ∀ j, j < xs.length → im.code.data[p+j]? = xs[j]?

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}

theorem Span.complete (h : Span pol a b) (first : Complete a) : Complete b := by
  intro p l link
  rcases h.fields link with old | ⟨_, hi⟩
  · exact Nat.le_trans (first _ _ old) h.grows
  · exact hi

theorem linked (h : checkedLink z im.entries = .ok im.code) : link z = .ok im.code := by
  unfold checkedLink at h
  cases he : link z with
  | error => rw [he] at h; contradiction
  | ok code =>
    rw [he] at h
    simp only [Except.bind, Bind.bind] at h
    cases hb : boundaries code with
    | error => rw [hb] at h; contradiction
    | ok ms =>
      rw [hb] at h
      repeat' first | contradiction | split at h
      cases h; rfl

theorem linked_size (h : checkedLink z im.entries = .ok im.code) :
    im.code.size = z.code.size :=
  (link_keep (linked h) (i := im.code.size)
    fun p l mem => .inr ((checkedLink_ok h).2.1 p l (by simpa using mem)).choose_spec.2.1).1

theorem Suffix.last (h : checkedLink z im.entries = .ok im.code) : Suffix pol z z im :=
  ⟨Nat.le_of_eq (linked_size h).symm, id, fun mem => (checkedLink_ok h).2.1 _ _ mem,
    fun _ _ _ safe => (link_keep (linked h) safe).2⟩

theorem Suffix.before (rest : Suffix pol b z im) (h : Span pol a b) : Suffix pol a z im := by
  refine ⟨Nat.le_trans h.grows rest.fits, fun mem => rest.marks (h.marks mem),
    fun mem => rest.fixes (h.links mem), ?_⟩
  intro i hi keep safe
  refine (rest.bytes i (Nat.lt_of_lt_of_le hi h.grows) keep ?_).trans (h.retains i hi keep)
  intro p l mem
  rcases h.fields (p := p) (l := l) (by simpa using mem) with old | ⟨lo,_⟩
  · exact safe p l (by simpa using old)
  · exact .inl (by omega)

theorem Suffix.relax {w : Policy} (rest : Suffix pol b z im)
    (less : ∀ i, w.keep i → pol.keep i) : Suffix w b z im :=
  {rest with bytes := fun i h yes => rest.bytes i h (less i yes)}

theorem Slice.eq (h : Slice im p xs) : (im.code.data.toList.drop p).take xs.length = xs := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  · rw [List.getElem?_drop, Array.getElem?_toList]
    exact h.read _ (by assumption)
  · exact (List.getElem?_eq_none (by omega)).symm

theorem Slice.first (h : Slice im p (xs ++ ys)) : Slice im p xs := by
  have bound := h.bound
  rw [List.length_append] at bound
  refine ⟨by omega, fun i hi => ?_⟩
  rw [h.read _ (by simp; omega), List.getElem?_append_left hi]

theorem Slice.rest (h : Slice im p (xs ++ ys)) : Slice im (p+xs.length) ys := by
  have bound := h.bound
  rw [List.length_append] at bound
  refine ⟨by omega, fun i hi => ?_⟩
  rw [Nat.add_assoc, h.read _ (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

#print axioms Suffix.last
#print axioms Slice.eq

end LeanExe.X86.Native.Interval
