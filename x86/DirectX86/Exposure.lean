module

public import DirectX86.Receive

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

structure View where
  frame : Frame
  image : Image
  labels : Builder
  slots : Nat

structure Seen {α : Type} (v : View) (x : Build α) (a : Builder) (result : α)
    (b : Builder) : Prop where
  run : x.run a = .ok (result,b)
  past : Complete a
  free : Clear (ending v.frame) a
  suffix : Suffix (ending v.frame) b v.labels v.image
  fits : b.slots ≤ v.slots

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {α β : Type} {x : Build α} {y : Build β} {u : α} {w : β}

theorem Seen.split {f : α → Build β} (h : Seen v (x >>= f) a w c)
    (one : Stays body x) (more : ∀ t, Stays body (f t)) :
    ∃ t b, Seen v x a t b ∧ Seen v (f t) b w c := by
  obtain ⟨t, mid, left, right⟩ := build_bind h.run
  have first := one left
  have rest := more _ right
  refine ⟨t, mid, ⟨left, h.past, h.free, h.suffix.before rest.body, ?_⟩,
    right, first.complete h.past, first.body.clear h.free, h.suffix, h.fits⟩
  exact Nat.le_trans (rest.slots rfl) h.fits

theorem Seen.bounds (h : Seen v x a u b) (keeps : Stays body x) :
    a.slots ≤ v.slots ∧ a.code.size ≤ b.code.size ∧ b.code.size ≤ v.image.code.size :=
  ⟨Nat.le_trans ((keeps h.run).slots rfl) h.fits, (keeps h.run).grows, h.suffix.fits⟩

theorem Seen.raw (h : Seen v (Native.raw xs) a () b) :
    Slice v.image a.code.size xs ∧ b.code.size = a.code.size + xs.length :=
  h.suffix.raw h.past h.free h.run

theorem Seen.rel (h : Seen v (Native.rel xs l) a () b) :
    Relative v.labels v.image a.code.size xs l ∧ b.code.size = a.code.size + xs.length + 4 :=
  h.suffix.rel h.past h.free h.run

theorem Seen.mark (h : Seen v (Native.mark l) a () b) :
    v.labels.labels[l]? = some (some a.code.size) ∧ b.code.size = a.code.size :=
  ⟨h.suffix.marks (marked h.run), by rw [(marking h.run).2]⟩

theorem Seen.fresh (h : Seen v Native.fresh a l b) :
    l = a.labels.size ∧ b.code.size = a.code.size := by
  cases h.run
  exact ⟨rfl,rfl⟩

theorem Seen.slot (h : Seen v (Native.slot i) a xs b) :
    xs = word (8*i) ∧ 8*(i+1) < 2^31 ∧ i < v.slots ∧ b.code.size = a.code.size := by
  have run := h.run
  unfold Native.slot at run
  split at run
  · cases run
    exact ⟨rfl, by assumption, Nat.le_trans (Nat.le_max_right ..) h.fits, rfl⟩
  · contradiction

theorem Seen.pure {u' : α} (h : Seen v (pure u) a u' b) : u = u' ∧ b = a := by
  cases h.run
  exact ⟨rfl,rfl⟩

#print axioms Seen.split
#print axioms Seen.rel
#print axioms Seen.slot

end LeanExe.X86.Native.Interval
