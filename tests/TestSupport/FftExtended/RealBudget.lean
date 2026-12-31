module

public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.Packed

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

theorem real_eq (xs : Array Float) (hs : xs.size < 2 ^ 29) :
    real xs = Packed.recover invPi halfPi (fft xs) := by
  have small : xs.size.toUInt64 < 536870912 := by
    rw [UInt64.lt_iff_toNat_lt, LeanExe.Dialect.size_toUInt64 xs (by omega)]
    exact hs
  rw [real, realWith, ite_eq_left small]
  exact congrArg _ (groups xs (by omega)).1

theorem real_bound (xs : Array Float) {m : ℕ} (hm : m < 28) (size : xs.size = 2 * 2 ^ m) :
    packed.real.bound xs ≤ 56 * 2 ^ m + 240 := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have hs : xs.size < 2 ^ 29 := by omega
  have small : xs.size.toUInt64 < 536870912 := by
    rw [UInt64.lt_iff_toNat_lt, LeanExe.Dialect.size_toUInt64 xs (by omega)]
    exact hs
  have eq : groupWith invPi halfPi xs = fft xs := (groups xs (by omega)).1
  have g : packed.groupWith.bound (invPi, halfPi, xs) ≤ 40 * 2 ^ m + 168 := by
    have q := Partition.powSize (m := m) (by omega)
    simp only [packed.groupWith.bound_eq, packed.coreWith.bound_eq,
      half (by omega) xs size, Verified.blockCost_eq, q.2.1, q.2.2, UInt64.toNat_zero]
    split <;> omega
  have f : (fft xs).size ≤ xs.size := by
    by_cases h : fft xs = #[]
    · simp [h]
    have ok := (fftWith_nonempty _ _ _ (by omega) h).2
    exact (fftWith_size _ _ _ m size (by omega) ok).le.trans size.ge
  rw [packed.real.bound_eq, packed.realWith.bound_eq, ite_eq_left small, eq,
    packed.recover.bound_eq]
  simp only [Verified.blockCost_eq, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_div,
    LeanExe.Dialect.size_toUInt64 (fft xs) (by omega), UInt64.reduceToNat]
  split <;> omega

def realBudget (m calls : Nat) := 4288 + calls * (72 * 2 ^ m + 296)

def RealCalls (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {m calls : ℕ}, m < 28 → xs.size = 2 * 2 ^ m →
    realBudget m calls ≤ 65536 * 65535 →
    let y := Packed.recover invPi halfPi (fft xs)
    Batch.Result bytes "real" [xs.map Float.toBits] [] y calls (realBudget m calls) ∧
    (y ≠ #[] → y.size = 2 * (2 ^ m + 1) ∧ ∀ k ≤ 2 ^ m,
      ApproxAt y k (Exact.dft (m+1) (fun i => Packed.samples xs i) k) (Packed.bound xs m))

theorem realRuns {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact packed.module dst bytes fmt) : RealCalls bytes := by
  intro xs m calls hm size room
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have initial : Ready packed.module packed.tables (initialHeap packed.tables)
      packed.module.initialStore := Ready.initial rfl packed.initial
  have rt : Verified.Runtime packed.module := ⟨rfl, rfl, rfl, rfl⟩
  have base : (initialHeap packed.tables).top.toNat = 4288 := by decide +kernel
  have cap : (packed.module.initialStore : Store Unit).memoryCap packed.module 0 = 65535 :=
    by decide +kernel
  constructor
  · rw [← real_eq xs (by omega)]
    refine Batch.tableResult (B := packed.real.bound) file rt rfl packed.real.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl) (Batch.doubles xs) ?_ (by rw [cap]; exact room)
    simp only [base, realBudget, Batch.charge, Array.size_map]
    have := real_bound xs hm size
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · intro ne
    have nonempty : fft xs ≠ #[] := fun h => ne (by rw [h]; rfl)
    exact Packed.recover_approx hm size (fftWith_nonempty _ _ _ (by omega) nonempty).2

#print axioms realRuns

theorem inv_eq (xs : Array Float) (hs : xs.size < 2^64) :
    inverseReal xs = Packed.restore xs := by
  unfold inverseReal inverseRealWith Packed.restore Packed.restoreWith
  dsimp only
  split
  next test =>
    obtain ⟨_, h, _, _⟩ := (Packed.test xs hs).mp test
    let ys := Packed.rejoin invPi halfPi xs (Packed.length xs)
    have sz : ys.size = 2 * (Packed.length xs).toNat :=
      (pairs (n := Packed.length xs) (by omega) _).1
    exact (groups ys (by omega)).2
  next => rfl

theorem inv_bound (xs : Array Float) {m : ℕ} (hm : m < 28) (size : xs.size = 2 * (2^m+1)) :
    packed.inverseReal.bound xs ≤ 72 * 2^m + 280 := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have hs : xs.size < 2^64 := by omega
  rw [packed.inverseReal.bound_eq, packed.inverseRealWith.bound_eq]
  split
  next test =>
    obtain ⟨_, _, shape, _⟩ := (Packed.test xs hs).mp test
    have hn : (Packed.length xs).toNat = 2^m := by omega
    let ys := Packed.rejoin invPi halfPi xs (Packed.length xs)
    have sz : ys.size = 2 * 2^m :=
      (pairs (n := Packed.length xs) (by omega) _).1.trans (by rw [hn])
    have q := Partition.powSize (m := m) (by omega)
    rw [packed.rejoin.bound_eq, Verified.blockCost_eq, (Packed.index _ (by omega)).1, hn]
    have b : packed.unGroupWith.bound (invPi, halfPi, ys) ≤ 56 * 2^m + 224 := by
      simp only [packed.unGroupWith.bound_eq, packed.coreWith.bound_eq,
        half (by omega) ys sz, Verified.blockCost_eq, q.2.1, q.2.2,
        LeanExe.Dialect.size_toUInt64 ys (by omega), UInt64.toNat_zero]
      split <;> omega
    exact (Nat.add_le_add_left b _).trans (by omega)
  next => simp only [Verified.blockCost_eq, UInt64.toNat_zero]; omega

def invBudget (m calls : Nat) := 4288 + calls * (88 * 2^m + 352)

def RestoreCalls (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {m calls : ℕ}, m < 28 → xs.size = 2 * (2^m+1) →
    invBudget m calls ≤ 65536 * 65535 →
    let y := Packed.restore xs
    Batch.Result bytes "inverseReal" [xs.map Float.toBits] [] y calls
      (invBudget m calls) ∧
    (y ≠ #[] → Uniform y (2^m) (Exact.ifft m (Exact.repack m (sig xs)))
      (2 * Packed.binMass xs m / 2^m) (Packed.restoreError m (Packed.binMass xs m) 0))

theorem restoreRuns {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact packed.module dst bytes fmt) : RestoreCalls bytes := by
  intro xs m calls hm size room
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have initial : Ready packed.module packed.tables (initialHeap packed.tables)
      packed.module.initialStore := Ready.initial rfl packed.initial
  have rt : Verified.Runtime packed.module := ⟨rfl, rfl, rfl, rfl⟩
  have base : (initialHeap packed.tables).top.toNat = 4288 := by decide +kernel
  have cap : (packed.module.initialStore : Store Unit).memoryCap packed.module 0 = 65535 :=
    by decide +kernel
  constructor
  · rw [← inv_eq xs (by omega)]
    refine Batch.tableResult (B := packed.inverseReal.bound) file rt rfl
      packed.inverseReal.trapFree rfl initial (tables_at [0, 1] (by decide) rfl)
      (Batch.doubles xs) ?_ (by rw [cap]; exact room)
    simp only [base, invBudget, Batch.charge, Array.size_map]
    have := inv_bound xs hm size
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · intro ne
    obtain ⟨d, _, s, _, _, h⟩ := Packed.restore_sound xs (by omega) ne
    have e : d = m := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2^d = 2^m by omega)
    exact e ▸ h

#print axioms restoreRuns

end Library.Numerics.Fourier.Fft.Extended
