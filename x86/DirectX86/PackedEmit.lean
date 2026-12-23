module

public import DirectX86.PackedText

@[expose] public section

namespace LeanExe.X86.Native

instance : TextBuffer PackedText where
  empty := ⟨0, 0⟩
  size := PackedText.size
  append bs c := c.emit bs
  replace32 := PackedText.replace32

namespace Packed

abbrev State := BuilderOf PackedText

def pack (b : Builder) : State := ⟨PackedText.pack b.code, b.labels, b.links, b.slots⟩

def Same {α : Type} (x : Build α) (y : Emit PackedText α) : Prop :=
  ∀ b, y.run (pack b) = (x.run b).map fun r => (r.1, pack r.2)

variable {α β : Type}

theorem ret (x : α) : Same (pure x) (pure x) := by intro; rfl

theorem fail (e : String) : Same (α := α) (throw e) (throw e) := by intro; rfl

theorem lift (e : Except String α) : Same (liftM e) (liftM e) := by
  intro b
  cases e <;> rfl

theorem bind {x : Build α} {y : Emit PackedText α} {f : α → Build β} {g : α → Emit PackedText β}
    (one : Same x y) (rest : ∀ a, Same (f a) (g a)) :
    Same (x >>= f) (y >>= g) := by
  intro b
  rw [StateT.run_bind, StateT.run_bind, one]
  cases x.run b with
  | error _ => rfl
  | ok r => exact rest r.1 r.2

theorem choose {c : Prop} [Decidable c] {x x' : Build α} {y y' : Emit PackedText α}
    (left : Same x y) (right : Same x' y') :
    Same (if c then x else x') (if c then y else y') := by
  split <;> assumption

theorem forList {f : α → β → Build (ForInStep β)}
    {g : α → β → Emit PackedText (ForInStep β)} (xs : List α) (b : β)
    (step : ∀ x z, Same (f x z) (g x z)) :
    Same (forIn xs b f) (forIn xs b g) := by
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons a xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply bind (step a b)
    rintro (_ | x)
    · exact ret _
    · exact ih x

theorem forRange {f : Nat → β → Build (ForInStep β)}
    {g : Nat → β → Emit PackedText (ForInStep β)} (r : Std.Legacy.Range) (b : β)
    (step : ∀ x z, Same (f x z) (g x z)) :
    Same (forIn r b f) (forIn r b g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forList _ _ step

theorem raw_same (xs : List UInt8) : Same (raw xs) (raw xs) := by
  intro b
  change Except.ok ((), {pack b with code := (pack b).code.emit xs}) =
    Except.ok ((), pack {b with code := emitChunk xs b.code})
  simp only [pack, PackedText.pack_emit]

theorem here_same : Same here here := by intro; rfl

theorem fresh_same : Same fresh fresh := by intro; rfl

theorem mark_same (l : Label) : Same (mark l) (mark l) := by
  intro b
  unfold mark
  simp only [StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, get, getThe,
    MonadStateOf.get, StateT.get, Except.bind, Except.pure, here, pack]
  split <;> rfl

theorem patch_same (pos n : Nat) : Same (patch pos n) (patch pos n) := by
  intro b
  unfold patch
  simp only [StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, get, getThe,
    MonadStateOf.get, StateT.get, Except.bind, Except.pure, here, pack]
  simp only [TextBuffer.size, PackedText.pack]
  split <;> split <;> try contradiction
  next _ ok =>
    have h := (Bool.and_eq_true_iff.mp ok).1
    change Except.ok ((), {pack b with code := (pack b).code.replace32 pos n}) =
      Except.ok ((), pack {b with code := put32 b.code pos n})
    simp only [pack, PackedText.pack_put32 b.code pos n (of_decide_eq_true h)]
  · rfl

theorem slot_same (i : Nat) : Same (slot i) (slot i) := by
  unfold slot
  split <;> intro b <;> rfl

theorem rel_same (xs : List UInt8) (l : Label) : Same (rel xs l) (rel xs l) := by
  unfold rel
  apply bind (raw_same _)
  intro
  apply bind here_same
  intro
  apply bind
  · intro b; rfl
  · intro; exact raw_same _

theorem jcc_same (cc : UInt8) (l : Label) : Same (jcc cc l) (jcc cc l) := rel_same _ _

theorem jump_same (l : Label) : Same (jump l) (jump l) := rel_same _ _

theorem loadA_same (i : Nat) : Same (loadA i) (loadA i) := by
  unfold loadA
  exact bind (slot_same i) fun _ => raw_same _

theorem loadC_same (i : Nat) : Same (loadC i) (loadC i) := by
  unfold loadC
  exact bind (slot_same i) fun _ => raw_same _

theorem saveA_same (i : Nat) : Same (saveA i) (saveA i) := by
  unfold saveA
  exact bind (slot_same i) fun _ => raw_same _

theorem move_same (j i : Nat) : Same (moveSlot j i) (moveSlot j i) := by
  unfold moveSlot
  split
  · exact ret _
  · exact bind (loadA_same _) fun _ => saveA_same _

theorem constant_same (i : Nat) (v : UInt64) : Same (constant i v) (constant i v) := by
  unfold constant
  exact bind (raw_same _) fun _ => saveA_same _

#print axioms patch_same
#print axioms rel_same

end Packed
end LeanExe.X86.Native
