module

public import TestSupport.FftVector.Payload
public import TestSupport.FftVector.Conjugate

@[expose] public section

/-! The row bytes interleave two real parts and two imaginary parts at each sample.  The layout bound counts both rows and the plan. -/

namespace FftVector.Plan

open Wasm LeanExe.ProofKit.Memory

def channel (x y : Array Float) (i : Nat) : Nat → Float
  | 0 => (sample x i).1
  | 1 => (sample y i).1
  | 2 => (sample x i).2
  | _ => (sample y i).2

def rows (A : Plan) (x y : Array Float) :=
  Image.ofBytes (32 * 2 ^ A.m) fun k =>
    Image.octet (channel x y (k / 32) (k / 8 % 4)).toBits (k % 8)

def loadRows (A : Plan) (x y : Array Float) (s : Store α) :=
  Image.load (A.rows x y) A.base s

variable {α : Type} {A : Plan} {s : Store α} {x y : Array Float} {i : Nat}

theorem word (hi : i < 2 ^ A.m) (a : UInt32) (l : Nat) (hl : l < 4)
    (ha : a.toNat = A.base + 32 * i + 8 * l) :
    (A.loadRows x y s).mem.read64 a = (channel x y i l).toBits := by
  apply Image.word64 (by omega) (by omega)
  intro j hj
  simp only [show (a.toNat + j - A.base) / 32 = i by omega,
    show (a.toNat + j - A.base) / 8 % 4 = l by omega, show (a.toNat + j - A.base) % 8 = j by omega]

theorem load_ready (h : A.Installed s) (x y : Array Float) :
    Frame A.toLayout s (A.loadRows x y s) ∧ Ready A (A.loadRows x y s) x y := by
  have w : Frame A.toLayout s (A.loadRows x y s) := Image.frame _ _ _ _
  refine ⟨w, ?_, table_keep h.2.1 w, preserved h.2.2 w⟩
  intro i hi
  have a := Layout.index hi.le
  have b := Layout.room hi
  refine ⟨?_, ?_, ?_⟩
  · rw [w.2.1, a]
    have := h.1
    omega
  · exact congrArg₂ pair (word hi _ 0 (by decide) (by omega))
      (word hi _ 1 (by decide) (by simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega))
  · exact congrArg₂ pair (word hi _ 2 (by decide) (by simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega))
      (word hi _ 3 (by decide) (by simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega))

end FftVector.Plan

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

open Library.Numerics.Fourier.Fft.Exact

theorem twice_swaps_le (m : Nat) : 2 * (swaps m).length ≤ 2 ^ m := by
  let s := (swaps m).toFinset
  have elements : ∀ i ∈ s, i < 2 ^ m ∧ i < bitrev m i := by
    intro i hi
    simpa only [s, List.mem_toFinset, swaps, List.mem_filter, List.mem_range,
      decide_eq_true_eq] using hi
  have dis : Disjoint s (s.image (bitrev m)) := by
    rw [Finset.disjoint_left]
    intro i hi mem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp mem
    have wrong := (elements _ hi).2
    rw [bitrev_bitrev _ _ (elements _ hj).1] at wrong
    exact lt_asymm wrong (elements _ hj).2
  have count : (s.image (bitrev m)).card = s.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    simpa only [bitrev_bitrev _ _ (elements i hi).1, bitrev_bitrev _ _ (elements j hj).1]
      using congrArg (bitrev m) eq
  have sub : s ∪ s.image (bitrev m) ⊆ Finset.range (2 ^ m) := by
    intro i hi
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hi with h | h
    · exact (elements _ h).1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact bitrev_lt _ _
  have nd : (swaps m).Nodup := List.nodup_range.filter _
  have size : s.card = (swaps m).length := List.toFinset_card_of_nodup nd
  have result := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, count, size, Finset.card_range] at result
  omega

theorem Plan.bytes (m : Nat) (hm : m ≤ 26) :
    (contiguous m hm).stop.toNat =
      64 + 32 * 2 ^ m + 16 * (2 ^ m / 2) + 8 * (swaps m).length ∧
    (contiguous m hm).stop.toNat ≤ 64 + 44 * 2 ^ m := by
  rw [stop, ptr_nat le_rfl]
  have := twice_swaps_le m
  refine ⟨rfl, ?_⟩
  change 64 + 32 * 2 ^ m + 16 * (2 ^ m / 2) + 8 * (swaps m).length ≤ 64 + 44 * 2 ^ m
  omega

end FftVector
