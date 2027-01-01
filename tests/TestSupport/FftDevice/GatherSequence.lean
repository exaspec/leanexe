module

public import TestSupport.FftDevice.GatherLaunch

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

#print axioms transforms

end Library.Numerics.Fourier.Fft.Radix.Gather
