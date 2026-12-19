module

public import Library.Numerics.Fourier.Lift.Compiled
public import Library.Numerics.Fourier.Lift.Spec
public import Verified.BoundFacts
public import LeanExe.Dialect.Lemmas
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-!
Closed forms of the allocation bounds that `verified_compile` generates for the lifted forcing.  The
bound of a call counts the bytes by which the allocator's `top` can rise, every block charged and no
freed block reused.  `forcingJet` charges its six literal arrays, 2,832 bytes; `liftJet` at most
9,528 bytes, the forcing's arrays, the four arrays of the parameters, the six arrays of one jet,
the arrays of `jetLayer` and `jetAffine`, and six empty arrays of a failed step; and `liftCoeffs`
on valid input at most `9824 N + 17304` bytes, `N` calls of the lifted jets, the nodes' records,
each channel's samples and the bridge's transform, and the four arrays of the result, which is
20,136,856 bytes for `N = 2048` and 643,842,968 bytes for `N = 65536`.  On invalid input `liftCoeffs` charges its four
empty arrays, 224 bytes.
-/

namespace Library.Numerics.Fourier.Lift

open LeanExe.Dialect
open Verified (blockCost blockCost_eq growCost_eq paidGrowCost_eq sumBelow sumBelow_le
  sumBelow_const)

theorem collect_le (rows : Array Library.Numerics.Interval.Interval) (m : UInt64) :
    compiled.collect.bound (rows, m) ≤ 16 * m.toNat + 112 := by
  rw [compiled.collect.bound_eq]
  split <;> simp only [blockCost_eq, UInt64.reduceToNat] <;> omega

theorem intervalAffine_le (W b lo hi : Array Float) (m n : UInt64) :
    compiled.intervalAffine.bound (W, b, lo, hi, m, n) ≤ 40 * m.toNat + 168 := by
  rw [compiled.intervalAffine.bound_eq]
  split
  · have := collect_le (LeanExe.build m fun i =>
      Library.Numerics.Interval.add (Library.Numerics.LinearAlgebra.Interval.Affine.rowDot W lo hi
        (i * n) 0 n) (Library.Numerics.Interval.point b[i.toNat]!)) m
    simp only [blockCost_eq] at this ⊢
    omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

theorem intervalMatVec_le (W lo hi : Array Float) (m n : UInt64) :
    compiled.intervalMatVec.bound (W, lo, hi, m, n) ≤ 40 * m.toNat + 168 := by
  rw [compiled.intervalMatVec.bound_eq]
  split
  · have := collect_le (LeanExe.build m fun i =>
      Library.Numerics.LinearAlgebra.Interval.Affine.rowDot W lo hi (i * n) 0 n) m
    simp only [blockCost_eq] at this ⊢
    omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

theorem jetAffine_le (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : UInt64) :
    compiled.jetAffine.bound (W, b, vlo, vhi, d1lo, d1hi, d2lo, d2hi, m, n) ≤
      120 * m.toNat + 840 := by
  rw [compiled.jetAffine.bound_eq]
  have h1 := intervalAffine_le W b vlo vhi m n
  have h2 := intervalMatVec_le W d1lo d1hi m n
  have h3 := intervalMatVec_le W d2lo d2hi m n
  split
  · omega
  · split <;> simp only [blockCost_eq, UInt64.reduceToNat] <;> omega

theorem collectJets_le (R : Array Library.Numerics.Interval.Jets.Jet2) (n : UInt64) :
    compiled.collectJets.bound (R, n) ≤ 48 * n.toNat + 336 := by
  rw [compiled.collectJets.bound_eq]
  split <;> simp only [blockCost_eq, UInt64.reduceToNat] <;> omega

theorem jetTanhVec_le (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) :
    compiled.jetTanhVec.bound (vlo, vhi, d1lo, d1hi, d2lo, d2hi, n) ≤ 120 * n.toNat + 392 := by
  rw [compiled.jetTanhVec.bound_eq]
  split
  · have := collectJets_le (LeanExe.build n fun k =>
      Library.Numerics.Interval.Jets.jetTanh
        (Library.Numerics.Interval.Jets.jetAt vlo vhi d1lo d1hi d2lo d2hi k)) n
    simp only [blockCost_eq] at this ⊢
    omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

theorem jetLayer_le (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : UInt64) :
    compiled.jetLayer.bound (W, b, vlo, vhi, d1lo, d1hi, d2lo, d2hi, m, n) ≤
      240 * m.toNat + 1568 := by
  rw [compiled.jetLayer.bound_eq]
  have h1 := jetAffine_le W b vlo vhi d1lo d1hi d2lo d2hi m n
  split
  · have h2 := jetTanhVec_le
      (Library.Numerics.Interval.Jets.jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vlo
      (Library.Numerics.Interval.Jets.jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vhi
      (Library.Numerics.Interval.Jets.jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1lo
      (Library.Numerics.Interval.Jets.jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1hi
      (Library.Numerics.Interval.Jets.jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2lo
      (Library.Numerics.Interval.Jets.jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2hi m
    split <;> (try simp only [blockCost_eq, UInt64.reduceToNat]) <;> omega
  · omega

/-- `forcingJet` charges its six literal arrays of five floats. -/
theorem forcingJetWith_bound (inv half : Array UInt64) (a b : Float) :
    compiled.forcingJetWith.bound (inv, half, a, b) = 2832 := by
  rw [compiled.forcingJetWith.bound_eq]
  norm_num [blockCost_eq, growCost_eq, paidGrowCost_eq]

theorem forcingJet_bound (a b : Float) : compiled.forcingJet.bound (a, b) = 2832 := by
  rw [compiled.forcingJet.bound_eq, forcingJetWith_bound]

theorem liftJetWith_le (inv half : Array UInt64) (p : Array Float) (a b : Float) :
    compiled.liftJetWith.bound (inv, half, p, a, b) ≤ 9528 := by
  rw [compiled.liftJetWith.bound_eq, forcingJetWith_bound]
  split
  · split
    · have hL := jetLayer_le (LeanExe.build 8 fun i => p[i.toNat]!)
        (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
        #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
        #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
        #[(forcingJetWith inv half a b).d2.hi] 8 1
      simp only [UInt64.reduceToNat] at hL
      split
      · have hA := jetAffine_le (LeanExe.build 32 fun i => p[(i + 16).toNat]!)
          (LeanExe.build 4 fun i => p[(i + 48).toNat]!)
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
            #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
            #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
            #[(forcingJetWith inv half a b).d2.hi] 8 1).vlo
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
            #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
            #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
            #[(forcingJetWith inv half a b).d2.hi] 8 1).vhi
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
            #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
            #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
            #[(forcingJetWith inv half a b).d2.hi] 8 1).d1lo
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
            #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
            #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
            #[(forcingJetWith inv half a b).d2.hi] 8 1).d1hi
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
            #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
            #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
            #[(forcingJetWith inv half a b).d2.hi] 8 1).d2lo
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(forcingJetWith inv half a b).val.lo]
            #[(forcingJetWith inv half a b).val.hi] #[(forcingJetWith inv half a b).d1.lo]
            #[(forcingJetWith inv half a b).d1.hi] #[(forcingJetWith inv half a b).d2.lo]
            #[(forcingJetWith inv half a b).d2.hi] 8 1).d2hi 4 8
        simp only [UInt64.reduceToNat] at hA
        split <;> simp only [blockCost_eq, growCost_eq, UInt64.reduceToNat, List.size_toArray,
          List.length_nil] <;> omega
      · simp only [blockCost_eq, growCost_eq, UInt64.reduceToNat, List.size_toArray,
          List.length_nil]
        omega
    · simp only [blockCost_eq, UInt64.reduceToNat]
      omega
  · simp only [blockCost_eq, UInt64.reduceToNat]
    omega

/-- `liftJet` charges at most 9,528 bytes. -/
theorem liftJet_bound_le (p : Array Float) (a b : Float) :
    compiled.liftJet.bound (p, a, b) ≤ 9528 := by
  rw [compiled.liftJet.bound_eq]
  exact liftJetWith_le _ _ p a b

theorem nodeVal_le (inv half : Array UInt64) (p : Array Float) (N j : UInt64) :
    compiled.nodeVal.bound (inv, half, p, N, j) ≤ 9528 := by
  rw [compiled.nodeVal.bound_eq]
  split
  · exact liftJetWith_le _ _ _ _ _
  · omega

theorem fftCoeffsWith_le (inv half : Array UInt64) (xs : Array Float) (L : Float) (M2 eta : Float)
    (N : ℕ) (hs : xs.size = 2 * N) (hN : N ≤ 65536) :
    compiled.fftCoeffsWith.bound (inv, half, xs, L, 16, M2, eta) ≤ 40 * N + 3144 := by
  have hsz : xs.size.toUInt64.toNat = 2 * N := by
    rw [size_toUInt64 xs (by omega), hs]
  have hn : (xs.size.toUInt64 / 2).toNat = N := by
    rw [UInt64.toNat_div, hsz]; simp
  have h2n : (2 * (xs.size.toUInt64 / 2)).toNat = 2 * N := by
    rw [UInt64.toNat_mul, hn]; simp only [UInt64.reduceToNat]; omega
  have hh : ((xs.size.toUInt64 / 2) / 2).toNat * 2 ≤ N := by
    rw [UInt64.toNat_div, hn]; simp only [UInt64.reduceToNat]; omega
  have hf : compiled.fftWith.bound (inv, half, xs) ≤ 40 * N + 168 := by
    rw [compiled.fftWith.bound_eq]
    split
    · rw [compiled.coreWith.bound_eq]
      simp only [blockCost_eq, h2n]
      omega
    · simp only [blockCost_eq, UInt64.reduceToNat]; omega
  have h33 : (2 * 16 + 1 : UInt64).toNat = 33 := rfl
  rw [compiled.fftCoeffsWith.bound_eq]
  split
  · split
    · split <;> simp only [blockCost_eq, UInt64.reduceToNat, h33] <;> omega
    · simp only [blockCost_eq, UInt64.reduceToNat]; omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

theorem channelCoeffs_le (inv half : Array UInt64) (p : Array Float) (vals : Array NodeVal)
    (N c : UInt64) (hN : N.toNat ≤ 65536) :
    compiled.channelCoeffs.bound (inv, half, p, vals, N, c) ≤ 56 * N.toNat + 3200 := by
  have h2 : (2 * N).toNat = 2 * N.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [compiled.channelCoeffs.bound_eq]
  split
  · have hs : (samplesOf vals N c).size = 2 * N.toNat := by
      unfold samplesOf; rw [build_size, h2]
    have := fftCoeffsWith_le inv half (samplesOf vals N c) 1.0 (m2I p c).hi (etaOf vals N c)
      N.toNat hs hN
    rw [compiled.samplesOf.bound_eq]
    simp only [blockCost_eq, h2]
    omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

/-- **The allocation of `liftCoeffs`.**  On valid input the call charges at most `9824 N + 17304`
bytes. -/
theorem liftCoeffs_bound_le (p : Array Float) (N : UInt64) (hN : N.toNat ≤ 65536) :
    compiled.liftCoeffs.bound (p, N) ≤ 9824 * N.toNat + 17304 := by
  rw [compiled.liftCoeffs.bound_eq, compiled.liftCoeffsWith.bound_eq]
  have hs : sumBelow (fun k => compiled.nodeVal.bound (Library.Numerics.Float64.Trig.invPi,
      Library.Numerics.Float64.Trig.halfPi, p, N, UInt64.ofNat k)) N.toNat ≤ N.toNat * 9528 := by
    rw [← sumBelow_const 9528 N.toNat]
    exact sumBelow_le fun k _ => nodeVal_le _ _ _ _ _
  split
  · simp only [compiled.concat4.bound_eq]
    have c0 := channelCoeffs_le Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi p (LeanExe.build N fun j =>
        nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p N j)
      N 0 hN
    have c1 := channelCoeffs_le Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi p (LeanExe.build N fun j =>
        nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p N j)
      N 1 hN
    have c2 := channelCoeffs_le Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi p (LeanExe.build N fun j =>
        nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p N j)
      N 2 hN
    have c3 := channelCoeffs_le Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi p (LeanExe.build N fun j =>
        nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p N j)
      N 3 hN
    split
    · split <;> simp only [blockCost_eq, UInt64.reduceToNat] <;> omega
    · simp only [blockCost_eq, UInt64.reduceToNat]; omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

/-- On invalid input `liftCoeffs` charges its four empty arrays. -/
theorem liftCoeffs_bound_invalid (p : Array Float) (N : UInt64)
    (h : (paramsOk p && validN N) = false) : compiled.liftCoeffs.bound (p, N) = 224 := by
  rw [compiled.liftCoeffs.bound_eq, compiled.liftCoeffsWith.bound_eq, h]
  simp only [Bool.false_eq_true, ↓reduceIte, blockCost_eq, UInt64.reduceToNat]

/-- The bound for `N = 2048`, the largest node count of the stored-input tests. -/
theorem liftCoeffs_bound_2048 (p : Array Float) :
    compiled.liftCoeffs.bound (p, 2048) ≤ 20136856 := by
  have := liftCoeffs_bound_le p 2048 (by decide)
  simpa using this

/-- **The allocation premise holds.**  For every `N` from 32 to 65,536, a store whose `top` lies at
most 3 GiB into memory, with the module's memory cap of 65,535 pages, has room for the bound of
`liftCoeffs`, which is the premise `heap.Within` of `liftCoeffs_master`. -/
theorem liftCoeffs_room (p : Array Float) (N : UInt64) (hN : N.toNat ≤ 65536)
    (heap : LeanExe.Pipeline.Heap) (store : Wasm.Store Unit)
    (htop : heap.top.toNat ≤ 3 * 2 ^ 30) (hcap : store.memoryCap compiled.module 0 = 65535) :
    heap.Within store compiled.module (compiled.liftCoeffs.bound (p, N)) := by
  have := liftCoeffs_bound_le p N hN
  unfold LeanExe.Pipeline.Heap.Within
  rw [hcap]
  omega

end Library.Numerics.Fourier.Lift
