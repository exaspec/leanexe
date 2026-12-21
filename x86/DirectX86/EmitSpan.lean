module

public import DirectX86.Span

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {α β : Type} {a b c : Builder} {pol : Policy}

theorem written (code : ByteArray) (xs : List UInt8) :
    (TextBuffer.append xs code).data.toList = code.data.toList ++ xs := rfl

theorem length (code : ByteArray) (xs : List UInt8) :
    (TextBuffer.append xs code).size = code.size + xs.length := by
  simpa using congrArg List.length (written code xs)

theorem earlier (code : ByteArray) (xs : List UInt8) (i : Nat) (h : i < code.size) :
    (TextBuffer.append xs code).data[i]? = code.data[i]? := by
  rw [← Array.getElem?_toList, written, List.getElem?_append_left (by simpa),
    Array.getElem?_toList]

theorem marking {l : Label} (run : (mark l).run a = .ok ((), b)) :
    a.labels[l]? = some none ∧ b = {a with labels := a.labels.set! l (some a.code.size)} := by
  by_cases h : a.labels[l]? = some none
  · simp only [mark, here, StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, Except.pure, h, beq_self_eq_true,
      ite_true] at run
    exact ⟨h, (Prod.mk.inj (Except.ok.inj run)).2.symm⟩
  · have ne : (a.labels[l]? == some none) = false := beq_eq_false_iff_ne.mpr h
    simp only [mark, here, StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, Except.pure, ne] at run
    contradiction

theorem marked {l : Label} (run : (mark l).run a = .ok ((), b)) :
    b.labels[l]? = some (some a.code.size) := by
  obtain ⟨found, rfl⟩ := marking run
  exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp found).1

def relative (a : Builder) (xs : List UInt8) (l : Label) : Builder :=
  let c := TextBuffer.append xs a.code
  { a with code := TextBuffer.append [0,0,0,0] c, links := a.links.push (c.size, l) }

theorem relative_eq (xs : List UInt8) (l : Label) :
    (rel xs l).run a = .ok ((), relative a xs l) := rfl

namespace Stays

theorem raw_t (xs : List UInt8) : Stays pol (raw xs) := by
  intro a b x run
  cases run
  refine ⟨?_, fun _ => Nat.le_refl _, fun i h _ => earlier _ _ i h, id, id, Or.inl⟩
  exact (length a.code xs).symm ▸ Nat.le_add_right _ _

theorem here_t : Stays pol here := by intro a b x run; cases run; exact .refl
theorem get_t : Stays pol (get : Build Builder) := by intro a b x run; cases run; exact .refl

theorem fresh_t : Stays pol fresh := by
  intro a b x run
  cases run
  refine ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ _ => rfl, ?_, id, Or.inl⟩
  intro l p found
  have lt := (Array.getElem?_eq_some_iff.mp found).1
  exact (Array.getElem?_push.trans (ite_eq_right (Nat.ne_of_lt lt))).trans found

theorem mark_t (l : Label) : Stays pol (mark l) := by
  intro a b x run
  obtain ⟨ok, rfl⟩ := marking run
  refine ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ _ => rfl, ?_, id, Or.inl⟩
  intro i p found
  have ne : l ≠ i := by rintro rfl; rw [found] at ok; cases ok
  exact (Array.getElem?_setIfInBounds_ne ne).trans found

theorem slot_t (i : Nat) : Stays pol (slot i) := by
  intro a b x run
  unfold slot at run
  split at run
  · cases run
    exact ⟨Nat.le_refl _, fun _ => Nat.le_max_left .., fun _ _ _ => rfl, id, id, Or.inl⟩
  · contradiction

theorem rel_t (xs : List UInt8) (l : Label) : Stays pol (rel xs l) := by
  intro a b x run
  rw [relative_eq] at run
  cases run
  have size : (relative a xs l).code.size = a.code.size + xs.length + 4 := by
    simp only [relative, length]; rfl
  refine ⟨by omega, fun _ => Nat.le_refl _, ?_, id, fun h => Array.mem_push.mpr (.inl h), ?_⟩
  · intro i hi _
    have lt : i < (TextBuffer.append xs a.code).size := by rw [length]; omega
    exact (earlier _ _ i lt).trans (earlier _ _ i hi)
  · intro p k mem
    rcases Array.mem_push.mp mem with old|eq
    · exact .inl old
    · have := (Prod.mk.inj eq).1
      rw [length] at this
      exact .inr ⟨by omega, by omega⟩

end Stays

#print axioms Stays.rel_t
#print axioms marked

end LeanExe.X86.Native.Interval
