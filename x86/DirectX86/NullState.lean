module

public import DirectX86.NullFields

/-! State preserved across either path through a slot. The child local
is unchanged until its first read, after which it contains zero. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {X : Setting} {l : Layout} {a s : Snapshot α}
  {r b c : IntRegs} {v w u : MachineView}

structure FrameEffect (a s : Snapshot α) : Prop where
  store : s.st = a.st
  params : s.ps = a.ps
  locals : ∀ i, i ≠ 8 → i ≠ 9 → s.ls[i]? = a.ls[i]?
  words : ∀ i, i ≠ 9 → i ≠ 10 → i ≠ 13 → i ≠ 14 → i ≠ 15 → s.ws i = a.ws i
  child : (s.ls[9]? = a.ls[9]? ∧ s.ws 10 = a.ws 10) ∨
    (s.ls[9]? = some (.i64 0) ∧ s.ws 10 = 0)

theorem FrameEffect.refl (s : Snapshot α) : FrameEffect s s :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, .inl ⟨rfl, rfl⟩⟩

theorem FrameEffect.inc (e : FrameEffect a s) : FrameEffect a s.inc := by
  refine ⟨e.store, e.params, ?_, ?_, ?_⟩
  · intro i ix y
    simpa [Snapshot.inc, List.getElem?_set, ix, Ne.symm ix] using e.locals i ix y
  · intro i ix x y z t
    simpa [Snapshot.inc, advanced, put, ix, y, z] using e.words i ix x y z t
  · simpa [Snapshot.inc, List.getElem?_set, advanced, put] using e.child

theorem FrameEffect.skip (e : FrameEffect a s) : FrameEffect a s.skip := by
  refine ⟨e.store, e.params, e.locals, ?_, e.child⟩
  intro i ix x y z t
  simp only [Snapshot.skip, masked, tested, compared, args, shiftedWords, unequal, put,
    y, z, ↓reduceIte]
  exact e.words i ix x y z t

theorem FrameEffect.nullRead (e : FrameEffect a s) (idx : Indexed s) :
    FrameEffect a s.nullRead := by
  refine ⟨e.store, e.params, ?_, ?_, .inr ⟨?_, rfl⟩⟩
  · intro i ix y
    simpa [Snapshot.nullRead, List.getElem?_set, y, Ne.symm y] using e.locals i ix y
  · intro i ix x y z t
    simp only [Snapshot.nullRead, checkedChild, unequal, reloaded, Point.push,
      Point.written, loaded, address32, wrapped, initialPoint, finalPoint, ready,
      put, x, y, z, t, ↓reduceIte, Bool.false_eq_true]
    exact e.skip.words i ix x y z t
  · simp [Snapshot.nullRead, idx.locals]

def EmptyInvariant (X : Setting) (l : Layout) (a : Snapshot α) (r : IntRegs)
    (v : MachineView) : Invariant α := fun s b w =>
  EmptyFields X l s b w ∧ FrameEffect a s ∧ preserve r b ∧ Outside X l.sp l.n v w

theorem empty_stable (a : Snapshot α) (r : IntRegs) (v : MachineView) :
    Stable X l (EmptyInvariant X l a r v) := by
  rintro s b c w u ⟨fields, eff, saved, same⟩ keep out
  exact ⟨fields.frame (fun g a b _ => keep g a b) out, eff,
    fun g a b d => (keep g a b).trans (saved g a b d), same.trans out⟩

#print axioms FrameEffect.inc
#print axioms FrameEffect.skip
#print axioms FrameEffect.nullRead
#print axioms empty_stable

end LeanExe.X86.Loop
