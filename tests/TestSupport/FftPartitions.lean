module

public import TestSupport.FftArguments
public import Library.Numerics.Fourier.Fft.SplitBatch

@[expose] public section

/-! Independent stores process whole rows.  Each store has its own bound for all calls, including warm-up. -/

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime LeanExe.Dialect
open Library.Numerics.Fourier.Fft

namespace FftBench.Parallel

def limit (m words calls : ℕ) : ℕ :=
  4288 + calls * (16 * words + 40 * 2^m + 280)

theorem bounds (n : UInt64) (xs : Array Float) (hs : xs.size < 2^62)
    (m : ℕ) (hm : m ≤ 28) (hn : n.toNat = 2^m) :
    compiled.fftBatch.bound (n,xs) ≤ 8 * xs.size + 40 * 2^m + 224 ∧
    compiled.ifftBatch.bound (n,xs) ≤ 8 * xs.size + 40 * 2^m + 224 := by
  by_cases h : ∃ d b : ℕ, n.toNat = 2^d ∧ xs.size = 2 * 2^d * b ∧ 0 < b ∧
      ∀ i < b, massOk xs (UInt64.ofNat (2 * 2^d * i)) (UInt64.ofNat (2 * 2^d)) = true
  · obtain ⟨d,b,len,size,pos,ok⟩ := h
    have : d = m := Nat.pow_right_injective le_rfl (len.symm.trans hn)
    subst d
    have eq : n = UInt64.ofNat (2^m) := by rw [← hn]; simp
    rw [eq, fftBatch_bound xs m b (by omega) size hs pos ok,
      ifftBatch_bound xs m b (by omega) size hs pos ok]
    omega
  · rw [fftBatch_bound_reject _ _ hs h, ifftBatch_bound_reject _ _ hs h]
    omega

def Worker (bytes : ByteArray) (back : Bool) (m : ℕ) (xs : Array Float) (calls : ℕ) : Prop :=
  Batch.Front.Result bytes (if back then "ifftBatch" else "fftBatch")
    [xs.map Float.toBits] [.i64 (UInt64.ofNat (2^m))]
    (Rectangle.transform back m xs) calls (limit m xs.size calls)

theorem worker {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) (back : Bool) {m : ℕ} (hm : m ≤ 28)
    (xs : Array Float) (calls : ℕ) (room : limit m xs.size calls ≤ 65536 * 65535)
    (fit : xs.size < 2^62) : Worker bytes back m xs calls := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  obtain ⟨a, b⟩ := bounds (UInt64.ofNat (2^m)) xs fit m hm (toNat_ofNat_lt (by omega))
  have initial : Ready compiled.module compiled.tables (initialHeap compiled.tables)
      compiled.module.initialStore := Ready.initial rfl compiled.initial
  have rt : Verified.Runtime compiled.module := ⟨rfl, rfl, rfl, rfl⟩
  have base : (initialHeap compiled.tables).top.toNat = 4288 := by decide +kernel
  have cap : (compiled.module.initialStore : Store Unit).memoryCap compiled.module 0 = 65535 :=
    by decide +kernel
  cases back
  · refine Batch.Front.tableResult (B := compiled.fftBatch.bound) file rt rfl
      compiled.fftBatch.trapFree rfl initial (tables_at [0, 1] (by decide) rfl)
      (Batch.Front.sized (UInt64.ofNat (2^m)) xs) ?_ (by rw [cap]; exact room)
    simp only [base, limit, Batch.charge, Array.size_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · refine Batch.Front.tableResult (B := compiled.ifftBatch.bound) file rt rfl
      compiled.ifftBatch.trapFree rfl initial (tables_at [0, 1] (by decide) rfl)
      (Batch.Front.sized (UInt64.ofNat (2^m)) xs) ?_ (by rw [cap]; exact room)
    simp only [base, limit, Batch.charge, Array.size_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

def Partitioned (bytes : ByteArray) : Prop :=
  ∀ (back : Bool) (m timed : ℕ) (xs : Array Float) (parts : List (Array Float)), m ≤ 28 →
    (∀ z ∈ xs :: parts, ∃ a : ℕ, 0 < a ∧ z.size = 2 * 2^m * a) →
    (parts.foldl (· ++ ·) xs).size < 2^62 →
    (∀ z ∈ xs :: parts, limit m z.size (timed+1) ≤ 65536 * 65535) →
    (∀ z ∈ xs :: parts, Worker bytes back m z (timed+1)) ∧
    Rectangle.transform back m (parts.foldl (· ++ ·) xs) =
      (parts.map (Rectangle.transform back m)).foldl Rectangle.combine (Rectangle.transform back m xs)

theorem partitioned {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : Partitioned bytes := by
  intro back m t xs parts hm shape fit room
  refine ⟨fun z hz => worker file back hm z _ (room z hz) ?_,
    Rectangle.split_many back hm xs parts shape fit⟩
  have a := room z hz
  unfold limit at a
  rw [Nat.succ_mul] at a
  omega

#print axioms worker
#print axioms partitioned

end FftBench.Parallel
