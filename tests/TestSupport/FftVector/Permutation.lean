module

public import TestSupport.FftVector.Layout
public import TestSupport.FftVector.Program

@[expose] public section

/-! Bit reversal by exchanges.  Each nontrivial orbit contributes one pair, smaller index first. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

open Exact

def swaps (m : Nat) := (List.range (2 ^ m)).filter fun i => decide (i < bitrev m i)

def fromIndex (m k i : Nat) :=
  if min i (bitrev m i) ∈ (swaps m).take k then bitrev m i else i

theorem from_zero (m i : Nat) : fromIndex m 0 i = i := by simp [fromIndex]

theorem from_last {m i : Nat} (hi : i < 2 ^ m) : fromIndex m (swaps m).length i = bitrev m i := by
  rw [fromIndex, List.take_length]
  rcases lt_trichotomy i (bitrev m i) with lt | eq | gt
  · rw [min_eq_left lt.le, ite_eq_left]
    simp [swaps, hi, lt]
  · split <;> first | rfl | exact eq
  · rw [min_eq_right gt.le, ite_eq_left]
    simp [swaps, bitrev_lt, bitrev_bitrev m i hi, gt]

theorem swap_lt {k m : Nat} (hk : k < (swaps m).length) :
    (swaps m)[k] < 2 ^ m ∧ (swaps m)[k] < bitrev m (swaps m)[k] := by
  have h := List.getElem_mem hk
  simpa only [swaps, List.mem_filter, List.mem_range, decide_eq_true_eq] using h

theorem swap_unused {k m : Nat} (hk : k < (swaps m).length) :
    (swaps m)[k] ∉ (swaps m).take k := by
  intro h
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at eq
  have nd : (swaps m).Nodup := List.nodup_range.filter _
  have := (List.Nodup.getElem_inj_iff nd).mp eq
  rw [List.length_take] at hj
  omega

theorem swap_pair {k m : Nat} (hk : k < (swaps m).length) :
    let a := (swaps m)[k]
    let b := bitrev m a
    fromIndex m k a = a ∧ fromIndex m k b = b ∧
    fromIndex m (k + 1) a = b ∧ fromIndex m (k + 1) b = a := by
  obtain ⟨ha, lt⟩ := swap_lt hk
  simp only [fromIndex, bitrev_bitrev _ _ ha, min_eq_left lt.le, min_eq_right lt.le,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton, swap_unused hk, false_or, ↓reduceIte, and_self]

theorem swap_other {k m i : Nat} (hk : k < (swaps m).length) (hi : i < 2 ^ m)
    (ha : i ≠ (swaps m)[k]) (hb : i ≠ bitrev m (swaps m)[k]) :
    fromIndex m (k + 1) i = fromIndex m k i := by
  have neq : min i (bitrev m i) ≠ (swaps m)[k] := by
    intro eq
    rcases min_choice i (bitrev m i) with h | h
    · exact ha (h.symm.trans eq)
    · rw [h] at eq
      rw [← eq, bitrev_bitrev _ _ hi] at hb
      exact hb rfl
  rw [fromIndex, fromIndex, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [List.mem_append, List.mem_singleton, or_iff_left neq]

end FftVector

namespace FftVector

open Wasm Wasm.Simd

def swap : Program :=
  [.localGet 3, .load32 0, .localTee 5, .v128Load 0, .localSet 7,
   .localGet 5, .v128Load 16, .localSet 8,
   .localGet 3, .load32 4, .localTee 6, .v128Load 0, .localSet 9,
   .localGet 6, .v128Load 16, .localSet 10,
   .localGet 5, .localGet 9, .v128Store 0,
   .localGet 5, .localGet 10, .v128Store 16,
   .localGet 6, .localGet 7, .v128Store 0,
   .localGet 6, .localGet 8, .v128Store 16,
   .localGet 3, .const 8, .add, .localTee 3, .localGet 4, .ltU, .br_if 0]

def invoke : Program := [.localGet 0, .localGet 1, .localGet 2, .call 1]

def transform : Wasm.Function :=
  { params := [.i32, .i32, .i32, .i32, .i32]
    locals := [.i32, .i32, .v128, .v128, .v128, .v128]
    body := .localGet 3 :: .localGet 4 :: .ltU :: .iff 0 0 [.loop 0 0 swap] [] :: invoke
    typeIdx := some 1 }

def args5 (p w len i stop : UInt32) : List Value :=
  [.i32 p, .i32 w, .i32 len, .i32 i, .i32 stop]

structure Scratch where
  a : Value
  b : Value
  c : Value
  d : Value
  e : Value
  f : Value

def frame (p w len i stop : UInt32) (r : Scratch) : Locals :=
  ⟨args5 p w len i stop, [r.a, r.b, r.c, r.d, r.e, r.f], []⟩

def afterSwap (l h : UInt32) (a b c d : C) : Scratch :=
  ⟨.i32 l, .i32 h, .v128 (lanes a.1 b.1), .v128 (lanes a.2 b.2),
    .v128 (lanes c.1 d.1), .v128 (lanes c.2 d.2)⟩

structure Pointers (s : Store α) (i l h : UInt32) : Prop where
  room : i.toNat + 8 ≤ s.mem.pages * 65536
  left : s.mem.read32 i = l
  right : s.mem.read32 (i + 4) = h

variable {α : Type} {m : Wasm.Module} {env : HostEnv α} {s : Store α} {Q : Assertion α}
  {p w len i stop l h : UInt32} {r : Scratch} {a b c d : C}

set_option maxRecDepth 2048 in
theorem wp_swap (pair : Pointers s i l h) (low : Holds s l a b) (high : Holds s h c d)
    (cont : wp m [.br_if 0] Q (put (put s l c d) h a b)
      {frame p w len (8 + i) stop (afterSwap l h a b c d) with
        values := [.i32 (if 8 + i < stop then 1 else 0)]} env) :
    wp m swap Q s (frame p w len i stop r) env := by
  have pi := pair.room
  have ok0 : ¬s.mem.pages * 65536 < i.toNat + 4 := by omega
  have ok4 : ¬s.mem.pages * 65536 < i.toNat + 4 + 4 := by omega
  have pl := low.room
  have ph := high.room
  simpa (disch := simp only [write_pages, UInt32.toNat_ofNat] <;> omega)
    [frame, args5, swap, ok0, ok4, pair.left, pair.right, low.real, low.imag, high.real, high.imag,
      load, wp_store, put, afterSwap, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

theorem wp_transform
    (run : wp m (if i < stop then [.loop 0 0 swap] else [])
      (fun c => match c with
        | .Fallthrough st loc => wp m invoke Q st {loc with values := []} env
        | _ => False)
      s (frame p w len i stop ⟨.i32 0, .i32 0, .v128 0, .v128 0, .v128 0, .v128 0⟩) env) :
    wp m transform.body Q s (transform.toLocals (args5 p w len i stop)) env := by
  simp [transform, args5, Wasm.Function.toLocals, ValueType.zero]
  refine wp_iff_cons (vs := []) (c := if i < stop then 1 else 0) rfl ?_
  simp [frame, args5] at run ⊢
  refine wp.conseq (fun c h => ?_) run
  cases c with
  | Fallthrough st loc => exact h
  | _ => exact False.elim h

theorem wp_invoke {post : Store α → List Value → Prop}
    (run : Runs false env m 1 s (arguments p w len).reverse post)
    (cont : ∀ st vs, post st vs → Q (.Fallthrough st {frame p w len i stop r with values := vs})) :
    wp m invoke Q s (frame p w len i stop r) env := by
  simp [invoke, frame, args5]
  refine wp_call_tw run.terminatesWith ?_
  exact fun st vs h => wp_nil.mpr (cont st vs h)

end FftVector
