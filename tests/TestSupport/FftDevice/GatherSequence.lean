module

public import TestSupport.FftDevice.GatherLaunch
public import Library.Numerics.Fourier.Fft.Permutation

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix.Gather

open LeanExe.PTX

def Sequence (first rest : LeanExe.PTX.Module) (xs : Array Float) (m : Nat)
    (scratch output : Array UInt64) : Prop :=
  let input := xs.map Float.toBits
  match m with
  | 0 => output = input
  | d+1 =>
    let next := data xs (d+1) 1
    next.size = scratch.size ∧ (pass first (d+1) input scratch).Meets next ∧
      Radix.Sequence rest (d+1) d 1 next input output

def Transforms (first rest : LeanExe.PTX.Module) : Prop :=
  ∀ (xs : Array Float) (m : Nat), Admissible xs m →
    (∀ scratch : Array UInt64, scratch.size = 2 * 2^m →
      Sequence first rest xs m scratch ((fft xs).map Float.toBits)) ∧
    (fft xs).size = 2 * 2^m ∧
    ∀ k < 2^m, ApproxAt (fft xs) k (Exact.fft m (sig xs) k) (radius xs m)

private theorem singleton {xs : Array Float} (h : Admissible xs 0) :
    (row xs 0 0).map Float.toBits = xs.map Float.toBits := by
  rw [← words_sample (row_size xs 0 h.small), ← words_sample h.size]
  have eq : FftVector.sample (row xs 0 0) 0 = FftVector.sample xs 0 :=
    FftVector.sample_copy xs (m := 0) (i := 0) (by decide) (by decide)
  unfold words
  congr 1
  funext i
  have hi : i.val / 2 = 0 := by omega
  simp only [hi, eq]

theorem transforms : Transforms kernel Radix.kernel := by
  intro xs m h
  obtain ⟨_,_,size,err⟩ := Radix.transforms xs m h
  refine ⟨?_,size,err⟩
  intro scratch sz
  have hm := h.small
  rw [show fft xs = row xs m m from fft_eq_bufs xs m h.size (by omega) h.accepted]
  cases m with
  | zero => exact singleton h
  | succ d =>
    exact ⟨(data_size xs 1 hm).trans sz.symm, pass_meets h sz,
      h.sequence d (by omega) (by rw [Array.size_map, h.size])⟩

open FftVector in
theorem host_inputs {m : Nat} (hm : m ≤ 28) (xs : Array Float) (a : Array UInt32)
    (size : a.size = 2^m) (zero : a[0]! = 0)
    (step : ∀ i, 0 < i → i < a.size →
      a[i]! = UInt32.ofNat ((a[i/2]! >>> 1).toNat + i%2 * (a.size/2))) :
    (∀ i < a.size, a[i]!.toNat < 2^m) ∧
      words (2^m) (fun i => sample xs a[i]!.toNat) = (copy xs m).map Float.toBits ∧
      (Array.ofFn fun g : Fin (2^m/2) =>
        pack a[2*g.val]!.toNat a[2*g.val+1]!.toNat) = indices m := by
  have small : 2^m ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) hm
  have rev (i : Nat) (hi : i < 2^m) : a[i]!.toNat = Exact.bitrev m i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hz : i = 0
      · rw [hz, zero, Exact.bitrev_zero]; rfl
      have lt := Exact.bitrev_lt m i
      rw [step i (by omega) (by omega), UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show (1:UInt32).toNat % 32 = 1 from rfl, pow_one, ih (i/2) (by omega) (by omega),
        size, ← Exact.bitrev_half, UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
  refine ⟨fun i hi => (rev i (by omega)).trans_lt (Exact.bitrev_lt m i), ?_, ?_⟩
  · have sz : (copy xs m).size = 2 * 2^m := row_size xs 0 hm
    rw [← words_sample sz]
    unfold words
    congr 1
    funext i
    have h : i.val / 2 < 2^m := by omega
    simp only [rev _ h, sample_copy xs (by omega) h]
  · unfold indices
    congr 1
    funext g
    rw [rev _ (by omega), rev _ (by omega)]
    rfl

#print axioms transforms
#print axioms host_inputs

end Library.Numerics.Fourier.Fft.Radix.Gather
