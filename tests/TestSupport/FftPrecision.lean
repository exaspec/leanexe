module

public import Library.Numerics.Fourier.Fft.InverseBatchMaster
public import Library.Numerics.Fourier.Fft.InverseMaster
public import Library.Numerics.Fourier.Fft.SplitBatch
public import Verified.Memory.Master

@[expose] public section

namespace FftBench.Precision

open Library.Numerics.Fourier.Fft
open Library.Numerics.Float64.Trig (invPi halfPi)
open LeanExe.Optimization Verified Verified.Memory

def Accurate (back : Bool) (xs ys : Array Float) (m : ℕ) : Prop :=
  ∀ k < 2 ^ m, ApproxAt ys k
    ((if back then Exact.idft else Exact.dft) m (sig xs) k)
    (if back then inverseRadius xs m else radius xs m)

def Signal (back : Bool) (xs ys : Array Float) : Prop :=
  ys = (if back then ifft else fft) xs ∧
  (ys ≠ #[] → ∃ m, xs.size = 2 * 2 ^ m ∧ ys.size = xs.size ∧ Accurate back xs ys m)

def Rows (back : Bool) (x : UInt64 × Array Float) (ys : Array Float) : Prop :=
  ys = (if back then ifftBatch else fftBatch) x.1 x.2 ∧
  (ys ≠ #[] → ∃ m b : ℕ, x.1.toNat = 2 ^ m ∧ x.2.size = 2 * 2 ^ m * b ∧
    0 < b ∧ ys.size = x.2.size ∧ ∀ c < b,
    Accurate back (blockOf x.2 (2^m) c) (blockOf ys (2^m) c) m)

private theorem small {m : ℕ} (fit : 2 * 2 ^ m < 536870912) : m ≤ 28 := by
  by_contra! h
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) h
  omega

private theorem accurate (back : Bool) (xs : Array Float) {m : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2^m) (ok : massOk xs 0 xs.size.toUInt64 = true) :
    Accurate back xs ((if back then ifft else fft) xs) m := by
  intro k hk
  cases back <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · simpa only [Exact.fft_eq_dft _ _ _ hk] using fft_radius xs m sz hm ok k hk
  · simpa only [Exact.ifft_eq_idft _ _ _ hk] using ifft_radius xs m sz hm ok k hk

private theorem signal (back : Bool) (xs : Array Float) (fit : xs.size < 536870912) :
    Signal back xs ((if back then ifft else fft) xs) := by
  refine ⟨rfl, fun ne => ?_⟩
  have accept : (∃ m : ℕ, xs.size = 2 * 2^m) ∧ massOk xs 0 xs.size.toUInt64 = true := by
    cases back
    · exact fftWith_nonempty invPi halfPi xs (by omega) ne
    · exact ifftWith_nonempty invPi halfPi xs (by omega) ne
  obtain ⟨⟨m, sz⟩, ok⟩ := accept
  have hm : m ≤ 28 := small (by omega)
  refine ⟨m, sz, ?_, accurate back xs hm sz ok⟩
  cases back
  · exact (fftWith_size invPi halfPi xs m sz (by omega) ok).trans sz.symm
  · exact (ifftWith_size invPi halfPi xs m sz (by omega) ok).trans sz.symm

private theorem rows (back : Bool) (x : UInt64 × Array Float) (fit : x.2.size < 536870912) :
    Rows back x ((if back then ifftBatch else fftBatch) x.1 x.2) := by
  obtain ⟨n, xs⟩ := x
  change xs.size < 536870912 at fit
  refine ⟨rfl, fun ne => ?_⟩
  have hs : xs.size < 2 ^ 62 := by omega
  have accept : ∃ m b : ℕ, n.toNat = 2^m ∧ xs.size = 2 * 2^m * b ∧ 0 < b ∧
      Rectangle.accepted xs m b := by
    cases back
    · exact fftBatchWith_nonempty invPi halfPi n xs hs ne
    · exact ifftBatchWith_nonempty invPi halfPi n xs hs ne
  obtain ⟨m, b, len, sz, count, ok⟩ := accept
  have hm := small ((Nat.le_mul_of_pos_right (2 * 2^m) count).trans_lt (sz ▸ fit))
  have h := Rectangle.transformed back hm sz hs count ok
  have eq : (if back then ifftBatch else fftBatch) n xs = Rectangle.transform back m xs := by
    cases back <;> simp [Rectangle.transform, ← len]
  refine ⟨m, b, len, sz, count, ?_, fun c hc => ?_⟩
  · rw [eq]; exact h.1
  · rw [eq, h.2 c hc]
    exact accurate back _ hm (blockOf_size _ _ _) ((Rectangle.accepted_iff sz hs).mp ok c hc)

def Holds (bytes : ByteArray) : Prop :=
  ∃ m, Wasm.Encoding.decode bytes = .ok m ∧
    Master m compiled.tables "fft" compiled.fft.bound (fun _ => True) (Signal false) ∧
    Master m compiled.tables "ifft" compiled.ifft.bound (fun _ => True) (Signal true) ∧
    Master m compiled.tables "fftBatch" compiled.fftBatch.bound (fun _ => True) (Rows false) ∧
    Master m compiled.tables "ifftBatch" compiled.ifftBatch.bound (fun _ => True) (Rows true)

theorem holds {dst : Wasm.Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : Holds bytes := by
  refine ⟨dst, file.decoded, ?_, ?_, ?_, ?_⟩
  · apply file.equivalent.master
    exact .of_trapFree compiled.fft.trapFree (tables_at [0,1] (by decide) rfl)
      fft_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      fun _ _ _ x ⟨_, _, h⟩ _ => signal false x (size_lt h.values.size_lt_memory32)
  · apply file.equivalent.master
    exact .of_trapFree compiled.ifft.trapFree (tables_at [0,1] (by decide) rfl)
      ifft_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      fun _ _ _ x ⟨_, _, h⟩ _ => signal true x (size_lt h.values.size_lt_memory32)
  · apply file.equivalent.master
    exact .of_trapFree compiled.fftBatch.trapFree (tables_at [0,1] (by decide) rfl)
      fftBatch_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      fun _ _ _ x ⟨_, _, _, _, ⟨_, _, h⟩⟩ _ => rows false x (size_lt h.values.size_lt_memory32)
  · apply file.equivalent.master
    exact .of_trapFree compiled.ifftBatch.trapFree (tables_at [0,1] (by decide) rfl)
      ifftBatch_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      fun _ _ _ x ⟨_, _, _, _, ⟨_, _, h⟩⟩ _ => rows true x (size_lt h.values.size_lt_memory32)

#print axioms holds

end FftBench.Precision
