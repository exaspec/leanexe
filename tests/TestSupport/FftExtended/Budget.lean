module

public import TestSupport.FftExtended.Compiled
public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Library.Numerics.Fourier.Fft.Extended

theorem prepare_bound {m : ℕ} (hm : m < 28) :
    compiled.prepare.bound (UInt64.ofNat (2 ^ m)) = 16 * 2 ^ m + 56 := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have ht : UInt64.ofNat (2 ^ m) < 268435456 := by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt (by omega)]
    exact hp
  rw [compiled.prepare.bound_eq, compiled.prepareWith.bound_eq, levels_pow _ (by omega),
    one_shiftLeft _ (by omega), ite_eq_left (by simp [ht]), compiled.cache.bound_eq,
    Verified.blockCost_eq, (Partition.powSize (m := m) (by omega)).2.2]
  omega

theorem groupBounds (xs : Array Float) {m : ℕ} (hm : m < 28) (size : xs.size = 2 * 2 ^ m) :
    let p := prepare (UInt64.ofNat (2 ^ m))
    compiled.grouped.bound xs ≤ 40 * 2 ^ m + 168 ∧
    compiled.unGrouped.bound xs ≤ 56 * 2 ^ m + 224 ∧
    compiled.planned.bound (p, xs) ≤ 32 * 2 ^ m + 112 ∧
    compiled.unPlanned.bound (p, xs) ≤ 48 * 2 ^ m + 168 := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have shape := half (by omega) xs size
  have eq : (prepare (UInt64.ofNat (2 ^ m))).size.toUInt64 = xs.size.toUInt64 :=
    congrArg Nat.toUInt64 ((prepared hm).size.trans size.symm)
  have q := Partition.powSize (m := m) (by omega)
  simp only [compiled.grouped.bound_eq, compiled.groupWith.bound_eq, compiled.unGrouped.bound_eq,
    compiled.unGroupWith.bound_eq, compiled.planned.bound_eq, compiled.unPlanned.bound_eq,
    eq, beq_self_eq_true, Bool.and_true,
    compiled.coreWith.bound_eq, compiled.cachedCore.bound_eq, Verified.blockCost_eq, shape,
    q.2.1, q.2.2, LeanExe.Dialect.size_toUInt64 xs hs, UInt64.toNat_zero]
  split <;> omega

def budget (n count : Nat) := 4288 + count * (80 * n + 280)

def PlanCalls (bytes : ByteArray) : Prop := ∀ (xs : Array Float) (m timed : ℕ),
  m < 28 → xs.size = 2 * 2 ^ m → budget (2 ^ m) (timed + 1) ≤ 65536 * 65535 →
  let n := UInt64.ofNat (2 ^ m)
  let p := prepare n
  let t := timed + 1
  let L := budget (2 ^ m) t
  Batch.Result bytes "prepare" [] [.i64 n] p t L ∧
  Batch.Result bytes "grouped" [xs.map Float.toBits] [] (fft xs) t L ∧
  Batch.Result bytes "unGrouped" [xs.map Float.toBits] [] (ifft xs) t L ∧
  Batch.Result bytes "planned" [p, xs.map Float.toBits] [] (fft xs) t L ∧
  Batch.Result bytes "unPlanned" [p, xs.map Float.toBits] [] (ifft xs) t L

theorem runs {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : PlanCalls bytes := by
  intro xs m timed hm size room
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have hs : xs.size < 2 ^ 30 := by omega
  have initial : Ready compiled.module compiled.tables (initialHeap compiled.tables)
      compiled.module.initialStore := Ready.initial rfl compiled.initial
  have rt : Verified.Runtime compiled.module := ⟨rfl, rfl, rfl, rfl⟩
  have base : (initialHeap compiled.tables).top.toNat = 4288 := by decide +kernel
  have cap : (compiled.module.initialStore : Store Unit).memoryCap compiled.module 0 = 65535 :=
    by decide +kernel
  have sz := (prepared hm).size
  obtain ⟨hg, hu, hpg, hpu⟩ := groupBounds xs hm size
  obtain ⟨ge, ue⟩ := groups xs hs
  obtain ⟨pe, pue⟩ := plans xs hm size
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Batch.tableResult (B := compiled.prepare.bound) file rt rfl compiled.prepare.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl)
      (Batch.scalar (UInt64.ofNat (2 ^ m))) ?_ (by rw [cap]; exact room)
    simp only [base, budget, Batch.charge, prepare_bound hm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [← ge]
    refine Batch.tableResult (B := compiled.grouped.bound) file rt rfl compiled.grouped.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl) (Batch.doubles xs) ?_ (by rw [cap]; exact room)
    simp only [base, budget, Batch.charge, Array.size_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [← ue]
    refine Batch.tableResult (B := compiled.unGrouped.bound) file rt rfl compiled.unGrouped.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl) (Batch.doubles xs) ?_ (by rw [cap]; exact room)
    simp only [base, budget, Batch.charge, Array.size_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [← pe]
    refine Batch.result (B := compiled.planned.bound) file rt rfl
      (file.equivalent.heapEntry compiled.planned.trapFree) rfl initial
      (Batch.cons (Batch.words _) rfl (Batch.doubles xs)) ?_ ?_ (by rw [cap]; exact room)
    · intro h s fit
      rwa [file.equivalent.within]
    · simp only [base, budget, Batch.charge, Array.size_map]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [← pue]
    refine Batch.result (B := compiled.unPlanned.bound) file rt rfl
      (file.equivalent.heapEntry compiled.unPlanned.trapFree) rfl initial
      (Batch.cons (Batch.words _) rfl (Batch.doubles xs)) ?_ ?_ (by rw [cap]; exact room)
    · intro h s fit
      rwa [file.equivalent.within]
    · simp only [base, budget, Batch.charge, Array.size_map]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

#print axioms prepare_bound
#print axioms groupBounds
#print axioms runs

end Library.Numerics.Fourier.Fft.Extended
