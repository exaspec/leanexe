module

public import TestSupport.FftDevice.Launch
public import Library.Numerics.Fourier.Fft.Propagation

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open FftVector LeanExe.Dialect Partition

structure Admissible (xs : Array Float) (m : Nat) : Prop where
  small : m ≤ 28
  size : xs.size = 2 * 2^m
  accepted : massOk xs 0 xs.size.toUInt64 = true

def row (xs : Array Float) (m j : Nat) := bufs (table m) (UInt64.ofNat (2^m)) (copy xs m) j

def samples (xs : Array Float) (m j : Nat) := sample (row xs m j)

def factors (m : Nat) : Nat → C :=
  let tw := table m
  fun i => tw[i]!

variable {xs : Array Float} {m j d : Nat}

theorem row_size (xs : Array Float) (j : Nat) (hm : m ≤ 28) :
    (row xs m j).size = 2 * 2^m := by
  rw [row, bufs_size _ _ _ (by rw [copy, build_size]), two_pow_toNat m (by omega)]

theorem words_sample {n : Nat} (sz : xs.size = 2*n) :
    words n (sample xs) = xs.map Float.toBits := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < 2*n
  · have hi' : i < xs.size := by omega
    have hd : i/2 < n := by omega
    obtain ⟨r,t⟩ := words_get (sample xs) hd
    rcases show i = 2 * (i/2) ∨ i = 2 * (i/2) + 1 by omega with h|h
    · rw [← h] at r
      rw [r, Array.getElem?_eq_getElem (by simpa using hi'), Array.getElem_map]
      simp [sample, ← h, getElem!_pos xs i hi']
    · rw [← h] at t
      rw [t, Array.getElem?_eq_getElem (by simpa using hi'), Array.getElem_map]
      simp [sample, ← h, getElem!_pos xs i hi']
  · rw [Array.getElem?_eq_none (by rw [words_size]; omega),
      Array.getElem?_eq_none (by rw [Array.size_map]; omega)]

set_option exponentiation.threshold 4096 in
theorem Admissible.finite (h : Admissible xs m) (hj : j ≤ m) (i : Nat) (hi : i < 2^m) :
    FinitePair (samples xs m j i) := by
  have hp : 2^m ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) h.small
  have sz := h.size
  have ok : massOk xs (UInt64.ofNat 0) (UInt64.ofNat xs.size) = true := by
    simpa [size_toUInt64 xs (by omega)] using h.accepted
  obtain ⟨fin,massBound⟩ := massOk_sound xs 0 xs.size (by omega) (by omega) ok
  rw [sz, mass_pairs] at massBound
  have bound := (mass_total_le xs m).trans (show _ ≤ 2^1000 by simpa using massBound)
  obtain ⟨b,hb,k,hk,rfl⟩ := decode_worker (d := m-j) (j := j) (g := i)
    (by rwa [Nat.sub_add_cancel hj])
  obtain ⟨fr,fi,_⟩ := stage_error xs m h.small (forall_mem_of_get xs fin) bound j hj b hb k hk
  exact ⟨fr,fi⟩

theorem Admissible.stage (h : Admissible xs m) (height : m = d+j+1) :
    Stage d j (samples xs m j) (factors m) (samples xs m (j+1)) := by
  have hm := h.small
  refine ⟨by omega, fun i hi => h.finite (by omega) i (by rwa [height]), ?_⟩
  intro b hb k hk e he
  exact stage_next (table m) m (copy xs m) (by omega) height hb hk he

#print axioms Admissible.stage

end Library.Numerics.Fourier.Fft.Radix
