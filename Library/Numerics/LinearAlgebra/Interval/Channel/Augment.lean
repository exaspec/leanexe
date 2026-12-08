module

public import Library.Numerics.LinearAlgebra.Interval.Spec
public import Library.Numerics.LinearAlgebra.Inflated.Master
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

/-!
A bias as one more term of a dot product.  For a row `w` of `n` weights, a bias `b`, and a box of
`n` intervals `lo` and `hi`, the arrays `w.push b`, `lo.push 1.0`, and `hi.push 1.0` describe the
dot product of `(w, b)` with `(z, 1)`, which is `w ⬝ᵥ z + b`, over a box that contains `(z, 1)`
whenever the first box contains `z`.  A statement for every point of the extended box therefore
gives the same statement for `w ⬝ᵥ z + b` at every point of the first box (`of_push_one`), so an
enclosure of dot products encloses a coordinate of an affine map: `dotEnclosure_push_one` for the
Lean function and `dotEnclosure_master_push_one` for the compiled export of the error-inflated
dot product.  The arrays' extraction from a tensor and their extension happen in the caller.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open scoped Matrix

theorem vec_push {n : ℕ} {xs : Array Float} (h : xs.size = n) (a : Float) :
    vec (n + 1) (xs.push a) = Fin.snoc (vec n xs) (value a.toBits) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · subst h
    simp [vec]
  · have hi : i.val < xs.size := h ▸ i.isLt
    have hi' : i.val < (xs.push a).size := by simp; omega
    simp only [vec, Fin.snoc_castSucc, Fin.val_castSucc, getElem!_pos (xs.push a) i.val hi',
      getElem!_pos xs i.val hi, Array.getElem_push_lt hi]

theorem dot_snoc {n : ℕ} (w z : Fin n → ℝ) (b c : ℝ) :
    (Fin.snoc w b : Fin (n + 1) → ℝ) ⬝ᵥ Fin.snoc z c = w ⬝ᵥ z + b * c := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- **The bias as a term on the point interval `[1, 1]`.**  A property of `(w, b) ⬝ᵥ z'` for every
`z'` of the box of `lo.push 1.0` and `hi.push 1.0` holds for `w ⬝ᵥ z + b` at every `z` of the box
of `lo` and `hi`. -/
theorem of_push_one {n : ℕ} {w lo hi : Array Float} {b : Float} {P : ℝ → Prop}
    (hw : w.size = n) (hl : lo.size = n) (hh : hi.size = n)
    (h : ∀ z ∈ Set.Icc (vec (n + 1) (lo.push 1.0)) (vec (n + 1) (hi.push 1.0)),
      P (vec (n + 1) (w.push b) ⬝ᵥ z)) :
    ∀ z ∈ Set.Icc (vec n lo) (vec n hi), P (vec n w ⬝ᵥ z + value b.toBits) := by
  intro z hz
  have h1 : value (1.0 : Float).toBits = 1 := one_value.2
  have hmem : (Fin.snoc z 1 : Fin (n + 1) → ℝ) ∈
      Set.Icc (vec (n + 1) (lo.push 1.0)) (vec (n + 1) (hi.push 1.0)) := by
    rw [vec_push hl, vec_push hh, h1]
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simpa using hz.1 i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simpa using hz.2 i
  have := h _ hmem
  rwa [vec_push hw, dot_snoc, mul_one] at this

/-- **`dotEnclosure` on a row with its bias.**  An accepted result of the error-inflated dot
product on `w.push b`, `lo.push 1.0`, and `hi.push 1.0` contains `w ⬝ᵥ z + b` for every `z` of the
box of `lo` and `hi`.  The inclusion clause of `dotEnclosure_master` gives the same for the
compiled export through `of_push_one`. -/
theorem dotEnclosure_push_one {n : ℕ} {w lo hi : Array Float} {b : Float}
    (hw : w.size = n) (hl : lo.size = n) (hh : hi.size = n) (hn : n + 1 < 2 ^ 64)
    (h : (Inflated.dotEnclosure (w.push b) (lo.push 1.0) (hi.push 1.0)).status = 0) :
    ∀ z ∈ Set.Icc (vec n lo) (vec n hi),
      Contains (Inflated.dotEnclosure (w.push b) (lo.push 1.0) (hi.push 1.0))
        (vec n w ⬝ᵥ z + value b.toBits) := by
  have hs : (w.push b).size = n + 1 := by simp [hw]
  obtain ⟨-, hc⟩ := Inflated.dotEnclosure_sound (by rw [hs]; exact hn) (by simp [hl]; omega)
    (by simp [hh]; omega) h
  rw [hs] at hc
  exact of_push_one hw hl hh hc

/-- A master theorem gives every weaker relation on its domain. -/
theorem master_weaken {α β : Type} [LeanExe.Pipeline.Represent α] [LeanExe.Pipeline.Represent β]
    {m : Wasm.Module} {tables : List (Array UInt64)} {name : String} {B : α → ℕ} {D : α → Prop}
    {R R' : α → β → Prop} (h : Verified.Master m tables name B D R)
    (hR : ∀ x y, D x → R x y → R' x y) : Verified.Master m tables name B D R' := by
  obtain ⟨k, hexp, f, hcall⟩ := h
  refine ⟨k, hexp, f, fun env heap store params x h1 h2 h3 h4 hD h5 =>
    (hcall env heap store params x h1 h2 h3 h4 hD h5).mono ?_⟩
  intro final values ⟨heap', hRx, rest⟩
  exact ⟨heap', hR x (f x) hD hRx, rest⟩

/-- **The compiled `dotEnclosure` on a row with its bias.**  The export `dotEnclosure` of the
error-inflated dot product, called on `w.push b`, `lo.push 1.0`, and `hi.push 1.0` with `lo` and
`hi` of the length of `w`, returns, with status 0, an interval that contains `w ⬝ᵥ z + b` for every
`z` of the box of `lo` and `hi`.  The call's premises and allocation are those of
`dotEnclosure_master`, from whose inclusion clause the statement follows by `of_push_one`. -/
theorem dotEnclosure_master_push_one :
    Verified.Master Inflated.compiled.module Inflated.compiled.tables "dotEnclosure" (fun _ => 0)
      (fun _ : Array Float × Array Float × Array Float => True)
      (fun x (r : Interval) => ∀ (w lo hi : Array Float) (b : Float),
        x = (w.push b, lo.push 1.0, hi.push 1.0) → lo.size = w.size → hi.size = w.size →
        r.status = 0 → ∀ z ∈ Set.Icc (vec w.size lo) (vec w.size hi),
          Contains r (vec w.size w ⬝ᵥ z + value b.toBits)) :=
  master_weaken Inflated.dotEnclosure_master fun x r _ h w lo hi b hx hl hh h0 => by
    subst hx
    have hc := (h.2.2.1 h0).2.2.2.2.2.2.1
    rw [Array.size_push] at hc
    exact of_push_one rfl hl hh hc

end Library.Numerics.LinearAlgebra.Interval.Channel
