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

private def fixed (m : Nat) := (Finset.range (2 ^ m)).filter fun i => bitrev m i = i

private theorem fixed_step (m : Nat) : (fixed (m+2)).card = 2 * (fixed m).card := by
  suffices (Finset.range 2 ×ˢ fixed m).card = (fixed (m+2)).card by
    simpa using this.symm
  apply Finset.card_bij fun p _ => 2 * (p.2 + p.1 * 2 ^ m) + p.1
  · rintro ⟨e, b⟩ h
    simp only [Finset.mem_product, fixed, Finset.mem_filter, Finset.mem_range] at h ⊢
    obtain ⟨he, hb, eq⟩ := h
    refine ⟨?_, ?_⟩
    · rw [pow_succ, pow_succ]
      interval_cases e <;> simp <;> omega
    · rw [bitrev_two_mul_add _ _ _ he, bitrev_add_top m b e hb he, eq, pow_succ]
      ring
  · rintro ⟨e, b⟩ h ⟨f, c⟩ k eq
    simp only [Finset.mem_product, Finset.mem_range] at h k
    change 2 * (b + e * 2 ^ m) + e = 2 * (c + f * 2 ^ m) + f at eq
    obtain rfl : e = f := by omega
    congr 1
    omega
  · intro q h
    obtain ⟨u, e, he, rfl⟩ : ∃ u e, e < 2 ∧ q = 2 * u + e :=
      ⟨q/2, q%2, by omega, (Nat.div_add_mod q 2).symm⟩
    have eq := (Finset.mem_filter.mp h).2
    rw [bitrev_two_mul_add _ _ _ he, bitrev, pow_succ,
      ← Nat.mul_assoc e (2 ^ m) 2] at eq
    have mid : bitrev m u + e * 2 ^ m = u := by omega
    refine ⟨(e, bitrev m u), ?_, by simp only [mid]⟩
    simp only [Finset.mem_product, fixed, Finset.mem_filter, Finset.mem_range]
    exact ⟨he, bitrev_lt m u, (bitrev_add_mul_pow m (bitrev m u) e).symm.trans
      (congrArg (bitrev m) mid)⟩

private theorem fixed_card (m : Nat) : (fixed m).card = 2 ^ ((m+1)/2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih _ => rw [fixed_step, ih, show (m+2+1)/2 = (m+1)/2+1 by omega, pow_succ']

private theorem count_pairs (s : Finset Nat) (f : Nat → Nat)
    (maps : ∀ i ∈ s, f i ∈ s) (inv : ∀ i ∈ s, f (f i) = i) :
    2 * (s.filter fun i => i < f i).card + (s.filter fun i => f i = i).card = s.card := by
  have pairs : (s.filter fun i => i < f i).card = (s.filter fun i => f i < i).card := by
    apply Finset.card_nbij' f f
    all_goals
      intro i hi
      obtain ⟨mem, h⟩ := Finset.mem_filter.mp hi
      simp only [SetLike.mem_coe, Finset.mem_filter, maps i mem, inv i mem, h, and_self]
  have rest := Finset.card_filter_add_card_filter_not (s := s.filter fun i => ¬ i < f i)
    (fun i => f i = i)
  have all := Finset.card_filter_add_card_filter_not (s := s) (fun i => i < f i)
  simp only [Finset.filter_filter,
    show ∀ i, (¬ i < f i) ∧ f i = i ↔ f i = i from fun i => by omega,
    show ∀ i, (¬ i < f i) ∧ ¬ f i = i ↔ f i < i from fun i => by omega] at rest
  omega

private theorem twice_swaps_add_fixed (m : Nat) :
    2 * (swaps m).length + 2 ^ ((m+1)/2) = 2 ^ m := by
  have count := count_pairs (Finset.range (2 ^ m)) (bitrev m)
    (fun i _ => Finset.mem_range.mpr (bitrev_lt m i))
    (fun i h => bitrev_bitrev m i (Finset.mem_range.mp h))
  have swaps_eq : (Finset.range (2 ^ m)).filter (fun i => i < bitrev m i) = (swaps m).toFinset := by
    ext
    simp [swaps]
  have nd : (swaps m).Nodup := List.nodup_range.filter _
  rw [swaps_eq, List.toFinset_card_of_nodup nd, Finset.card_range] at count
  rw [← fixed_card]
  exact count

theorem swaps_length (m : Nat) : (swaps m).length = (2 ^ m - 2 ^ ((m+1)/2)) / 2 := by
  have := twice_swaps_add_fixed m
  omega

theorem twice_swaps_le (m : Nat) : 2 * (swaps m).length ≤ 2 ^ m :=
  Nat.le.intro (twice_swaps_add_fixed m)

theorem Plan.bytes (m : Nat) (hm : m ≤ 26) :
    (contiguous m hm).stop.toNat =
      64 + 32 * 2 ^ m + 16 * (2 ^ m / 2) + 8 * (swaps m).length ∧
    (contiguous m hm).stop.toNat ≤ 64 + 44 * 2 ^ m := by
  rw [stop, ptr_nat le_rfl]
  have := twice_swaps_le m
  refine ⟨rfl, ?_⟩
  change 64 + 32 * 2 ^ m + 16 * (2 ^ m / 2) + 8 * (swaps m).length ≤ 64 + 44 * 2 ^ m
  omega

#print axioms swaps_length
#print axioms Plan.bytes

end FftVector
