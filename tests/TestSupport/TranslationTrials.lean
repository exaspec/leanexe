module

public import TestSupport.Batch
public import Verified.Examples.Signed
public import Verified.Examples.Wgsl
public import Demos.Drone.Verified

@[expose] public section

open Wasm Verified Verified.Examples Verified.Memory LeanExe.Optimization

namespace Translation.Trials

variable {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}

def SignedRuns (data : ByteArray) : Prop :=
  ∀ (n : UInt64) (seed : Int64) (timed : Nat),
    Batch.Result data "triple" [] [.i64 n, .i64 seed.toUInt64]
      (Signed.triple n seed) (timed + 1) 4096

theorem signedRuns (file : Artifact Signed.compiled.module dst bytes fmt) : SignedRuns bytes := by
  intro n seed timed
  refine Batch.result (B := Signed.compiled.triple.bound) file ⟨rfl, rfl, rfl, rfl⟩ rfl
    (file.equivalent.heapEntry Signed.compiled.triple.trapFree) rfl
    (Ready.initial rfl Signed.compiled.initial) (Batch.scalar (n, seed))
    (fun _ _ _ => trivial) ?_ (by decide +kernel)
  rw [Signed.compiled.triple.bound_eq, Batch.charge, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  exact Nat.le_refl _

def limit (cost : Nat → Nat) (n timed : Nat) := 4096 + (timed + 1) * (8 * n + 56 + cost n)

structure Sample (cost : Nat → Nat) where
  words : UInt64
  timed : Nat
  fits : limit cost words.toNat timed ≤ 65536 * 65535

def scanSmall : Sample blockCost := ⟨4096, 256, by decide +kernel⟩
def scanLarge : Sample blockCost := ⟨131072, 16, by decide +kernel⟩

def ScanRuns (data : ByteArray) : Prop :=
  ∀ (s : Sample blockCost) (xs : Array UInt64), xs.size = s.words.toNat →
    Batch.Result data "wordScan" [xs] [.i64 s.words] (Wgsl.wordScan xs s.words)
      (s.timed + 1) (limit blockCost s.words.toNat s.timed)

theorem scanRuns (file : Artifact Wgsl.compiled.module dst bytes fmt) : ScanRuns bytes := by
  intro s xs size
  refine Batch.result (B := Wgsl.compiled.wordScan.bound) file ⟨rfl, rfl, rfl, rfl⟩ rfl
    (file.equivalent.heapEntry Wgsl.compiled.wordScan.trapFree) rfl
    (Ready.initial rfl Wgsl.compiled.initial)
    (Batch.cons (Batch.words xs) rfl (Batch.scalar s.words))
    (fun _ _ h => (file.equivalent.within _ _ _).mpr h) ?_ s.fits
  rw [Wgsl.compiled.wordScan.bound_eq, Batch.charge, Batch.charge, Nat.add_zero, size]
  exact Nat.le_refl _

def plannerCost (_ : Nat) := 2251064

def terrainShort : Sample plannerCost := ⟨15, 32, by decide +kernel⟩
def terrainLong : Sample plannerCost := ⟨64, 8, by decide +kernel⟩

def PlannerRuns (data : ByteArray) : Prop :=
  ∀ (s : Sample plannerCost) (xs : Array UInt64), xs.size = s.words.toNat →
    Batch.Result data "compute" [xs] [] (Demos.Drone.compute xs)
      (s.timed + 1) (limit plannerCost s.words.toNat s.timed)

open Demos.Drone.Verified in
theorem plannerRuns (file : Artifact compiled.module dst bytes fmt) : PlannerRuns bytes := by
  intro s xs size
  refine Batch.result (B := compiled.compute.bound) file ⟨rfl, rfl, rfl, rfl⟩ rfl
    (file.equivalent.heapEntry compiled.compute.trapFree) rfl
    (Ready.initial rfl compiled.initial) (Batch.words xs)
    (fun _ _ h => (file.equivalent.within _ _ _).mpr h) ?_ s.fits
  rw [Batch.charge, Batch.charge, Nat.add_zero, size]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (compute_bound xs) _)) _

#print axioms signedRuns
#print axioms scanSmall
#print axioms scanLarge
#print axioms scanRuns
#print axioms terrainShort
#print axioms terrainLong
#print axioms plannerRuns

end Translation.Trials
