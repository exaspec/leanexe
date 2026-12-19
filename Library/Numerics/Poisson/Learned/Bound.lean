module

public import Library.Numerics.Poisson.Learned.Compiled
public import Library.Numerics.Poisson.Learned.Proof
public import Verified.BoundFacts
public import LeanExe.Dialect.Lemmas
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-!
Closed forms of the allocation bounds that `verified_compile` generates for the learned operator's
checker.  The bound counts the bytes by which the allocator's `top` can rise, every block charged
and no freed block reused.  The lemmas from `collect_le` to `channelCoeffs_le` restate, for this
module's generated constants, the closed forms that the lift's `Bound.lean` proves for its own
module, with the same proofs.  `learnedPoisson_bound_le` bounds the call by
`9824 N + 133200 m + 85000` bytes, `m = lo.size - 1`, on input that passes the size check, and by 0
bytes on other input, which the program rejects before it allocates; `learnedPoisson_bound_128`
gives 27,194,376 bytes for `m = 128` and `N = 1024`, and `learnedPoisson_bound_max` 54,303,752
bytes for every input.  `learnedPoisson_room` turns these into the premise `heap.Within` of the
master and call theorems for every store whose `top` lies at most 3 GiB into memory under a cap of
65,535 pages.  `initial_room` states the premise for the store in which the module starts, whose
`top` is 4,288 and whose cap is 65,535 pages; a host that places the arguments raises `top` by
their blocks, at most 14,384 bytes for accepted sizes, before the call.
-/

namespace Library.Numerics.Poisson.Learned

open LeanExe.Dialect
open Verified (blockCost blockCost_eq growCost_eq paidGrowCost_eq sumBelow sumBelow_le
  sumBelow_const)
open Library.Numerics.Fourier.Lift (nodeVal)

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

theorem liftJetWith_le (inv half : Array UInt64) (p : Array Float) (a b : Float) :
    compiled.liftJetWith.bound (inv, half, p, a, b) ≤ 9528 := by
  rw [compiled.liftJetWith.bound_eq, forcingJetWith_bound]
  split
  · split
    · have hL := jetLayer_le (LeanExe.build 8 fun i => p[i.toNat]!)
        (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
        #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
        #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
        #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1
      simp only [UInt64.reduceToNat] at hL
      split
      · have hA := jetAffine_le (LeanExe.build 32 fun i => p[(i + 16).toNat]!)
          (LeanExe.build 4 fun i => p[(i + 48).toNat]!)
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1).vlo
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1).vhi
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1).d1lo
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1).d1hi
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1).d2lo
          (Library.Numerics.Interval.Jets.jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
            (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).val.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d1.hi] #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.lo]
            #[(Library.Numerics.Fourier.Lift.forcingJetWith inv half a b).d2.hi] 8 1).d2hi 4 8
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

theorem channelCoeffs_le (inv half : Array UInt64) (p : Array Float) (vals : Array Library.Numerics.Fourier.Lift.NodeVal)
    (N c : UInt64) (hN : N.toNat ≤ 65536) :
    compiled.channelCoeffs.bound (inv, half, p, vals, N, c) ≤ 56 * N.toNat + 3200 := by
  have h2 : (2 * N).toNat = 2 * N.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [compiled.channelCoeffs.bound_eq]
  split
  · have hs : (Library.Numerics.Fourier.Lift.samplesOf vals N c).size = 2 * N.toNat := by
      unfold Library.Numerics.Fourier.Lift.samplesOf; rw [build_size, h2]
    have := fftCoeffsWith_le inv half (Library.Numerics.Fourier.Lift.samplesOf vals N c) 1.0 (Library.Numerics.Fourier.Lift.m2I p c).hi (Library.Numerics.Fourier.Lift.etaOf vals N c)
      N.toNat hs hN
    rw [compiled.samplesOf.bound_eq]
    simp only [blockCost_eq, h2]
    omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega


theorem liftCoeffsWith_le (p : Array Float) (N : UInt64) (hN : N.toNat ≤ 65536) :
    compiled.liftCoeffsWith.bound (Library.Numerics.Float64.Trig.invPi,
      Library.Numerics.Float64.Trig.halfPi, p, N) ≤ 9824 * N.toNat + 17304 := by
  rw [compiled.liftCoeffsWith.bound_eq]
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

/-! ### The cells and layers of the checker -/

theorem affineCell_le (P : Array Float) (off cin cout : UInt64)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n c i : UInt64) :
    compiled.affineCell.bound (P, off, cin, cout, vlo, vhi, d1lo, d1hi, d2lo, d2hi, n, c, i) ≤
      56 * cin.toNat + 1416 := by
  rw [compiled.affineCell.bound_eq]
  have := jetAffine_le (LeanExe.build cin fun j => P[(off + c * cin + j).toNat]!)
    (LeanExe.build 1 fun _ => P[(off + cout * cin + c).toNat]!)
    (LeanExe.build cin fun j => vlo[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => vhi[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d1lo[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d1hi[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d2lo[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d2hi[(j * n + i).toNat]!) 1 cin
  simp only [blockCost_eq, UInt64.reduceToNat] at this ⊢
  omega

theorem spectralCell_le (inv half : Array UInt64) (xs : Array Float) (L : Float) (P : Array Float)
    (offR cin cout : UInt64) (relo rehi imlo imhi : Array Float) (c i : UInt64) :
    compiled.spectralCell.bound (inv, half, xs, L, P, offR, cin, cout, 16, relo, rehi, imlo, imhi,
      c, i) = cin.toNat * 1920 := by
  have h33 : (2 * 16 + 1 : UInt64).toNat = 33 := rfl
  rw [compiled.spectralCell.bound_eq, Verified.loopCost_const]
  simp only [blockCost_eq, h33]

theorem collectJets_mul_le (R : Array Library.Numerics.Interval.Jets.Jet2) (c n : UInt64)
    (h : c.toNat * n.toNat < 2 ^ 64) :
    compiled.collectJets.bound (R, c * n) ≤ 48 * (c.toNat * n.toNat) + 336 := by
  have := collectJets_le R (c * n)
  rwa [UInt64.toNat_mul, Nat.mod_eq_of_lt h] at this

theorem liftedField_le (inv half : Array UInt64) (P xs : Array Float) (n : UInt64)
    (hn : n.toNat ≤ 1024) :
    compiled.liftedField.bound (inv, half, P, xs, n) ≤ 10304 * n.toNat + 448 := by
  rw [compiled.liftedField.bound_eq]
  have hs : sumBelow (fun k => compiled.liftJetWith.bound (inv, half, P, xs[(UInt64.ofNat k).toNat]!,
      xs[(UInt64.ofNat k + 1).toNat]!)) n.toNat ≤ n.toNat * 9528 := by
    rw [← sumBelow_const 9528 n.toNat]
    exact sumBelow_le fun k _ => liftJetWith_le _ _ _ _ _
  have h4 : (4 * n).toNat = 4 * n.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  split
  · have := collectJets_le (LeanExe.build (4 * n) fun p =>
      (LeanExe.build n fun k => liftCell (Library.Numerics.Fourier.Lift.liftJetWith inv half P
        xs[k.toNat]! xs[(k + 1).toNat]!))[(p % n).toNat]!.chan (p / n)) (4 * n)
    rw [h4] at this
    simp only [blockCost_eq, h4] at this ⊢
    omega
  · simp only [blockCost_eq, UInt64.reduceToNat]; omega

theorem fourierField_le (inv half : Array UInt64)
    (xs P relo rehi imlo imhi vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64)
    (hn : n.toNat ≤ 1024) :
    compiled.fourierField.bound (inv, half, xs, P, relo, rehi, imlo, imhi, vlo, vhi, d1lo, d1hi,
      d2lo, d2hi, n) ≤ 37760 * n.toNat + 392 := by
  rw [compiled.fourierField.bound_eq]
  have h4 : (4 * n).toNat = 4 * n.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have hs : sumBelow (fun k => compiled.affineCell.bound (P, 52, 4, 4, vlo, vhi, d1lo, d1hi, d2lo,
      d2hi, n, UInt64.ofNat k / n, UInt64.ofNat k % n) + compiled.spectralCell.bound (inv, half, xs,
      1.0, P, 72, 4, 4, 16, relo, rehi, imlo, imhi, UInt64.ofNat k / n, UInt64.ofNat k % n))
      (4 * n).toNat ≤ (4 * n).toNat * 9320 := by
    rw [← sumBelow_const 9320 (4 * n).toNat]
    refine sumBelow_le fun k _ => ?_
    have := affineCell_le P 52 4 4 vlo vhi d1lo d1hi d2lo d2hi n (UInt64.ofNat k / n)
      (UInt64.ofNat k % n)
    rw [spectralCell_le]
    simp only [UInt64.reduceToNat] at this ⊢
    omega
  have hc := collectJets_le (LeanExe.build (4 * n) fun k =>
    Library.Numerics.Interval.Jets.jetAdd
      (Library.Numerics.Fourier.Fno.affineCell P 52 4 4 vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n))
      (Library.Numerics.Fourier.Fno.spectralCell inv half xs 1.0 P 72 4 4 16 relo rehi imlo imhi
        (k / n) (k % n))) (4 * n)
  rw [h4] at hs hc
  simp only [blockCost_eq, h4]
  omega

theorem affineLayer_le (P : Array Float) (off cin cout : UInt64)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) (hc : cout.toNat ≤ 8)
    (hn : n.toNat ≤ 1024) :
    compiled.affineLayer.bound (P, off, cin, cout, vlo, vhi, d1lo, d1hi, d2lo, d2hi, n) ≤
      cout.toNat * n.toNat * (56 * cin.toNat + 1536) + 392 := by
  rw [compiled.affineLayer.bound_eq]
  have hm : (cout * n).toNat = cout.toNat * n.toNat := by
    rw [UInt64.toNat_mul]
    have : cout.toNat * n.toNat ≤ 8 * 1024 := Nat.mul_le_mul hc hn
    omega
  have hs : sumBelow (fun k => compiled.affineCell.bound (P, off, cin, cout, vlo, vhi, d1lo, d1hi,
      d2lo, d2hi, n, UInt64.ofNat k / n, UInt64.ofNat k % n)) (cout * n).toNat ≤
      (cout * n).toNat * (56 * cin.toNat + 1416) := by
    rw [← sumBelow_const (56 * cin.toNat + 1416) (cout * n).toNat]
    exact sumBelow_le fun k _ => affineCell_le _ _ _ _ _ _ _ _ _ _ _ _ _
  have hcj := collectJets_le (LeanExe.build (cout * n) fun k =>
    Library.Numerics.Fourier.Fno.affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n)
      (k % n)) (cout * n)
  rw [hm] at hs hcj
  simp only [blockCost_eq, hm]
  nlinarith

theorem tanhLayer_le (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (c n : UInt64)
    (hc : c.toNat ≤ 8) (hn : n.toNat ≤ 1024) :
    compiled.tanhLayer.bound (vlo, vhi, d1lo, d1hi, d2lo, d2hi, c, n) ≤
      120 * (c.toNat * n.toNat) + 392 := by
  rw [compiled.tanhLayer.bound_eq]
  have hm : (c * n).toNat = c.toNat * n.toNat := by
    rw [UInt64.toNat_mul]
    have : c.toNat * n.toNat ≤ 8 * 1024 := Nat.mul_le_mul hc hn
    omega
  have hcj := collectJets_le (LeanExe.build (c * n) fun k =>
    Library.Numerics.Interval.Jets.jetTanh
      (Library.Numerics.Interval.Jets.jetAt vlo vhi d1lo d1hi d2lo d2hi k)) (c * n)
  rw [hm] at hcj
  simp only [blockCost_eq, hm]
  omega

theorem forcingJetWith_tables (a b : Float) :
    compiled.forcingJetWith.bound (Library.Numerics.Float64.Trig.invPi,
      Library.Numerics.Float64.Trig.halfPi, a, b) = 2832 := forcingJetWith_bound _ _ a b

/-- The enclosures on `m ≤ 256` cells from `N ≤ 2048` samples charge at most
`9824 N + 133200 m + 85000` bytes. -/
theorem enclosuresWith_le (P : Array Float) (N m : UInt64) (hN : N.toNat ≤ 2048)
    (hm : m.toNat ≤ 256) :
    compiled.enclosuresWith.bound (Library.Numerics.Float64.Trig.invPi,
      Library.Numerics.Float64.Trig.halfPi, P, N, m) ≤
      9824 * N.toNat + 133200 * m.toNat + 85000 := by
  have hn : (2 * m + 1).toNat = 2 * m.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have hm1 : (m + 1).toNat = m.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have hm2 : (2 * m + 2).toNat = 2 * m.toNat + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [compiled.enclosuresWith.bound_eq]
  set cf := Library.Numerics.Fourier.Lift.liftCoeffsWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi P N with hcf
  set F := liftedField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi P
    (meshPoints m) (2 * m + 1) with hF
  set G := fourierField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    (meshPoints m) P cf.relo cf.rehi cf.imlo cf.imhi F.vlo F.vhi
    F.d1lo F.d1hi F.d2lo F.d2hi (2 * m + 1) with hG
  set H := affineLayer P 1128 4 8 G.vlo G.vhi G.d1lo G.d1hi G.d2lo G.d2hi (2 * m + 1) with hH
  set T := tanhLayer H.vlo H.vhi H.d1lo H.d1hi H.d2lo H.d2hi 8 (2 * m + 1) with hT
  set V := affineLayer P 1168 8 1 T.vlo T.vhi T.d1lo T.d1hi T.d2lo T.d2hi (2 * m + 1) with hV
  have a1 := liftCoeffsWith_le P N (by omega)
  have a3 := liftedField_le Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    P (meshPoints m) (2 * m + 1) (by omega)
  have a4 := fourierField_le Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi (meshPoints m) P cf.relo cf.rehi cf.imlo cf.imhi F.vlo F.vhi
    F.d1lo F.d1hi F.d2lo F.d2hi (2 * m + 1) (by omega)
  have a5 := affineLayer_le P 1128 4 8 G.vlo G.vhi G.d1lo G.d1hi G.d2lo G.d2hi (2 * m + 1)
    (by decide) (by omega)
  have a6 := tanhLayer_le H.vlo H.vhi H.d1lo H.d1hi H.d2lo H.d2hi 8 (2 * m + 1) (by decide)
    (by omega)
  have a7 := affineLayer_le P 1168 8 1 T.vlo T.vhi T.d1lo T.d1hi T.d2lo T.d2hi (2 * m + 1)
    (by decide) (by omega)
  rw [hn] at a3 a4 a5 a6 a7
  simp only [UInt64.reduceToNat] at a5 a6 a7
  simp only [compiled.meshPoints.bound_eq, forcingJetWith_tables, sumBelow_const, blockCost_eq,
    hm1, hm2, UInt64.reduceToNat]
  split_ifs <;> omega

/-- **The allocation of `learnedPoisson`.**  On input whose sizes and counts pass the size check,
the call charges at most `9824 N + 133200 m + 85000` bytes for `m = lo.size - 1`; on other input
it charges nothing. -/
theorem learnedPoisson_bound_le (P lo up : Array Float) (N : UInt64) (hlo : lo.size < 2 ^ 64) :
    compiled.learnedPoisson.bound (P, lo, up, N) ≤
      if shapeOk P lo up N = true then 9824 * N.toNat + 133200 * (lo.size - 1) + 85000 else 0 := by
  rw [compiled.learnedPoisson.bound_eq, compiled.learnedPoissonWith.bound_eq]
  by_cases hs : shapeOk P lo up N = true
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hs' := hs
    simp only [shapeOk, Bool.and_eq_true, cellCountOk_iff, sampleCountOk_iff] at hs'
    obtain ⟨⟨-, ⟨k, hk, hkm⟩⟩, ⟨j, hj5, hj, hjN⟩⟩ := hs'
    have h256 : (lo.size.toUInt64 - 1).toNat ≤ 256 := by
      rw [hkm]; exact (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
    have h2048 : N.toNat ≤ 2048 := by
      rw [hjN]; exact (Nat.pow_le_pow_right (by norm_num) hj).trans (by norm_num)
    have hpos : 1 ≤ lo.size := by
      by_contra h0
      have : lo.size.toUInt64 = 0 := by
        rw [show lo.size = 0 by omega]; rfl
      rw [this] at hkm
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hk
      simp at hkm
      omega
    have hm := cells_word (lo := lo) hpos hlo
    split
    · have := enclosuresWith_le P N (lo.size.toUInt64 - 1) h2048 h256
      rw [hm] at this
      exact this
    · omega
  · rw [ite_eq_right hs, ite_eq_right hs]

/-- The bound at `m = 128` cells and `N = 1024` samples, the stored example's accepted mesh. -/
theorem learnedPoisson_bound_128 (P lo up : Array Float) (hlo : lo.size = 129) :
    compiled.learnedPoisson.bound (P, lo, up, 1024) ≤ 27194376 := by
  have := learnedPoisson_bound_le P lo up 1024 (by omega)
  rw [hlo] at this
  split at this <;> (try simp only [UInt64.reduceToNat] at this) <;> omega

/-- The bound for every input: at most 54,303,752 bytes, attained in form at `m = 256` and
`N = 2048`. -/
theorem learnedPoisson_bound_max (P lo up : Array Float) (N : UInt64) (hlo : lo.size < 2 ^ 64) :
    compiled.learnedPoisson.bound (P, lo, up, N) ≤ 54303752 := by
  have := learnedPoisson_bound_le P lo up N hlo
  split at this
  · rename_i hs
    simp only [shapeOk, Bool.and_eq_true, cellCountOk_iff, sampleCountOk_iff] at hs
    obtain ⟨⟨-, ⟨k, hk, hkm⟩⟩, ⟨j, hj5, hj, hjN⟩⟩ := hs
    have h2048 : N.toNat ≤ 2048 := by
      rw [hjN]; exact (Nat.pow_le_pow_right (by norm_num) hj).trans (by norm_num)
    have : lo.size - 1 ≤ 256 := by
      by_cases h0 : lo.size = 0
      · omega
      · have hm := cells_word (lo := lo) (by omega) hlo
        rw [← hm, hkm]; exact (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
    omega
  · omega

/-- **The allocation premise holds.**  A store whose `top` lies at most 3 GiB into memory, with the
memory cap of 65,535 pages, has room for the bound of every call of `learnedPoisson`, the premise
`heap.Within` of `learnedPoisson_master` and `learnedPoisson_call`. -/
theorem learnedPoisson_room (P lo up : Array Float) (N : UInt64) (hlo : lo.size < 2 ^ 64)
    (heap : LeanExe.Pipeline.Heap) (store : Wasm.Store Unit)
    (htop : heap.top.toNat ≤ 3 * 2 ^ 30) (hcap : store.memoryCap compiled.module 0 = 65535) :
    heap.Within store compiled.module (compiled.learnedPoisson.bound (P, lo, up, N)) := by
  have := learnedPoisson_bound_max P lo up N hlo
  unfold LeanExe.Pipeline.Heap.Within
  rw [hcap]
  omega

theorem initial_top : (Verified.initialHeap compiled.tables).top.toNat = 4288 := by
  decide +kernel

theorem initial_cap :
    (compiled.module.initialStore : Wasm.Store Unit).memoryCap compiled.module 0 = 65535 := by
  decide +kernel

/-- The store in which the module starts, with the heap of `compiled.initial`, has room for the
bound of every call of `learnedPoisson`. -/
theorem initial_room (P lo up : Array Float) (N : UInt64) (hlo : lo.size < 2 ^ 64) :
    (Verified.initialHeap compiled.tables).Within (compiled.module.initialStore : Wasm.Store Unit)
      compiled.module
      (compiled.learnedPoisson.bound (P, lo, up, N)) :=
  learnedPoisson_room P lo up N hlo _ _ (by rw [initial_top]; norm_num) initial_cap

end Library.Numerics.Poisson.Learned
