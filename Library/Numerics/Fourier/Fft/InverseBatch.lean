module

public import Library.Numerics.Fourier.Fft.BatchMaster
public import Library.Numerics.Fourier.Fft.Inverse

@[expose] public section

/-!
The batched inverse transform `ifftBatch n xs` in terms of `ifft`.  `ifft_get` states each float of
`ifft xs` as the float of the transform proper of the conjugate signal, `core (conj xs) m`, divided
by `n` and negated at the odd positions.  `ifftBatch` computes the same floats for each signal on
the shared buffers: `loadConj` writes the bit-reversed copy of the conjugate signal, which
`loadConj_eq` identifies with `copy (conj (blockOf xs n c)) m`, the stages of `stage_loop_pair` give
`core (conj (blockOf xs n c)) m`, and `storeScaled` writes the divided floats into the block
(`loop_store_map`).  For `n = 2 ^ m` and an array of `2 n b` floats, `b > 0`, whose signals pass
`massOk`, `ifftBatch_get` states that float `i` of the result is float `i mod 2 n` of `ifft` of
signal `i / 2 n`, and `ifftBatch_eq` that each block of the result is `ifft` of its signal, float for
float.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open Library.Numerics.Reductions.Binary64 (loop_eq_foldl)

/-- The parity test of the programs on a word index. -/
theorem even_beq (i : ℕ) (hi : i < 2 ^ 63) : (UInt64.ofNat i % 2 == 0) = decide (i % 2 = 0) := by
  have hm2 : (UInt64.ofNat i % 2).toNat = i % 2 := by
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)]; rfl
  by_cases h : i % 2 = 0
  · rw [decide_eq_true h, beq_iff_eq]; apply UInt64.toNat.inj; rw [hm2, h]; rfl
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h'; rw [beq_iff_eq] at h'
    have := congrArg UInt64.toNat h'; rw [hm2] at this; exact h this

/-- `ifft` of `2 · 2 ^ m` floats that `massOk` accepts: float `j` is float `j` of the transform
proper of the conjugate signal divided by `2 ^ m`, negated at the odd positions. -/
theorem ifft_get (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62)
    (hok : massOk xs 0 xs.size.toUInt64 = true) :
    (ifft xs).size = 2 * 2 ^ m ∧ ∀ j < 2 * 2 ^ m, (ifft xs)[j]! =
      if UInt64.ofNat j % 2 == 0 then (core (conj xs) m)[j]! / (UInt64.ofNat (2 ^ m)).toFloat
      else -(core (conj xs) m)[j]! / (UInt64.ofNat (2 ^ m)).toFloat := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hcs : (core (conj xs) m).size = 2 * 2 ^ m := by
    rw [core, bufs_size _ _ _ (by rw [copy, build_size]) m, two_pow_toNat m hm]
  have hfft : coreWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      (conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) = core (conj xs) m := by
    rw [coreWith_eq _ _ _ m hm]; rfl
  have hifft : ifft xs = ifftWith Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi xs := rfl
  obtain ⟨hls, hlg⟩ := loop_map (core (conj xs) m) (fun i y => if i % 2 == 0 then
      y / (UInt64.ofNat (2 ^ m)).toFloat
      else -y / (UInt64.ofNat (2 ^ m)).toFloat) (by omega)
  rw [hifft, ifftWith_accepted _ _ xs m hsz hm hok, hfft]
  exact ⟨by rw [hls, hcs], fun j hj => hlg j (by rw [hcs]; exact hj)⟩

/-- `loadConj` of the signal at float `2 · 2 ^ m · c` is `copy` of the conjugate of that signal. -/
theorem loadConj_eq (xs : Array Float) (m c : ℕ) (hm : m < 30) (base : UInt64)
    (hbase : base.toNat = 2 * 2 ^ m * c) (hc : 2 * 2 ^ m * c + 2 * 2 ^ m ≤ 2 ^ 62)
    (dst : Array Float) (hd : dst.size = 2 * 2 ^ m) :
    loadConj xs (UInt64.ofNat m) (UInt64.ofNat (2 ^ m)) base dst =
      copy (conj (blockOf xs (2 ^ m) c)) m := by
  have hp : 2 ^ m < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hm
  have hN := two_pow_toNat m (by omega)
  have hbs : (blockOf xs (2 ^ m) c).size = 2 * 2 ^ m := blockOf_size _ _ _
  obtain ⟨hs, hg⟩ := loop_set (2 * UInt64.ofNat (2 ^ m)) dst
    (fun i => if i % 2 == 0 then xs[(base + (2 * reverse (UInt64.ofNat m) (i / 2) + i % 2)).toNat]!
      else -xs[(base + (2 * reverse (UInt64.ofNat m) (i / 2) + i % 2)).toNat]!)
    (by rw [hN, hd])
  unfold loadConj
  apply array_ext_get
  · rw [hs, hd, copy, build_size, hN]
  · intro j hj
    rw [hs, hd] at hj
    rw [hg j (by rw [hN]; exact hj)]
    have hq : j / 2 < 2 ^ m := by omega
    have hjj : j = 2 * (j / 2) + j % 2 := by omega
    have hcopy := copy_get (conj (blockOf xs (2 ^ m) c)) m (j / 2) (j % 2) (by omega) hq (by omega)
    rw [← hjj] at hcopy
    have hr := Exact.bitrev_lt m (j / 2)
    have hlt : 2 * Exact.bitrev m (j / 2) + j % 2 < 2 * 2 ^ m := by omega
    rw [show copy (conj (blockOf xs (2 ^ m) c)) m = LeanExe.build (2 * UInt64.ofNat (2 ^ m))
        (fun i => (conj (blockOf xs (2 ^ m) c))[(2 * reverse (UInt64.ofNat m) (i / 2) +
          i % 2).toNat]!) from rfl,
      hcopy, conj_get _ (by omega) _ (by rw [hbs]; exact hlt),
      blockOf_get xs (2 ^ m) c _ hlt]
    have hi := reverse_index m (j / 2) (j % 2) (by omega) hq (by omega)
    rw [← hjj] at hi
    have hidx : (base + (2 * reverse (UInt64.ofNat m) (UInt64.ofNat j / 2) +
        UInt64.ofNat j % 2)).toNat = 2 * 2 ^ m * c + (2 * Exact.bitrev m (j / 2) + j % 2) := by
      rw [UInt64.toNat_add, hi, hbase]
      omega
    rw [hidx, show (2 * Exact.bitrev m (j / 2) + j % 2) % 2 = j % 2 by omega,
      even_beq j (by omega)]
    by_cases h : j % 2 = 0
    · rw [decide_eq_true h, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right h]; rfl

/-- A loop that writes `g i src[i]` into `out` at float `base + i`, leaving the other floats. -/
theorem loop_store_map (N base : UInt64) (g : UInt64 → Float → Float) (src out : Array Float)
    (hb : base.toNat + N.toNat ≤ out.size) (hs : out.size < 2 ^ 63) :
    (LeanExe.loop N out fun i o => o.set! (base + i).toNat (g i src[i.toNat]!)).size =
      out.size ∧
    ∀ idx < out.size,
      (LeanExe.loop N out fun i o => o.set! (base + i).toNat (g i src[i.toNat]!))[idx]! =
        if base.toNat ≤ idx ∧ idx < base.toNat + N.toNat then
          g (UInt64.ofNat (idx - base.toNat)) src[idx - base.toNat]!
        else out[idx]! := by
  rw [loop_eq_foldl]
  suffices hK : ∀ K ≤ N.toNat,
      ((List.range K).foldl (fun o i => o.set! (base + UInt64.ofNat i).toNat
        (g (UInt64.ofNat i) src[(UInt64.ofNat i).toNat]!)) out).size = out.size ∧
      ∀ idx < out.size, ((List.range K).foldl (fun o i => o.set! (base + UInt64.ofNat i).toNat
        (g (UInt64.ofNat i) src[(UInt64.ofNat i).toNat]!)) out)[idx]! =
        if base.toNat ≤ idx ∧ idx < base.toNat + K then
          g (UInt64.ofNat (idx - base.toNat)) src[idx - base.toNat]!
        else out[idx]! by
    exact hK N.toNat le_rfl
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    obtain ⟨hsz, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hidx : (base + UInt64.ofNat K).toNat = base.toNat + K := by
      rw [UInt64.toNat_add, toNat_ofNat_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hidx, toNat_ofNat_lt (by omega)]
    set acc := (List.range K).foldl (fun o i => o.set! (base + UInt64.ofNat i).toNat
      (g (UInt64.ofNat i) src[(UInt64.ofNat i).toNat]!)) out
    refine ⟨by simp [hsz], fun idx hidx' => ?_⟩
    rw [get_set acc _ _ idx (by rw [hsz]; omega), hg idx hidx']
    by_cases h1 : idx = base.toNat + K
    · rw [ite_eq_left h1, ite_eq_left (show base.toNat ≤ idx ∧ idx < base.toNat + (K + 1) by omega),
        show idx - base.toNat = K by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : base.toNat ≤ idx ∧ idx < base.toNat + K
      · rw [ite_eq_left h2, ite_eq_left (show base.toNat ≤ idx ∧ idx < base.toNat + (K + 1) by omega)]
      · rw [ite_eq_right h2, ite_eq_right (show ¬ (base.toNat ≤ idx ∧ idx < base.toNat + (K + 1)) by
          omega)]

/-- `ifftBatch` of `2 · 2 ^ m · b` floats whose signals pass: float `i` of the result is float
`i mod 2 n` of `ifft` of signal `i / 2 n`, `n = 2 ^ m`. -/
theorem ifftBatch_get (xs : Array Float) (m b : ℕ) (hm : m < 30) (hsz : xs.size = 2 * 2 ^ m * b)
    (hs : xs.size < 2 ^ 62) (hb0 : 0 < b)
    (hok : ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true) :
    (ifftBatch (UInt64.ofNat (2 ^ m)) xs).size = xs.size ∧ ∀ i < xs.size,
      (ifftBatch (UInt64.ofNat (2 ^ m)) xs)[i]! =
        (ifft (blockOf xs (2 ^ m) (i / (2 * 2 ^ m))))[i % (2 * 2 ^ m)]! := by
  have hp : 2 ^ m < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hm
  have hN := two_pow_toNat m (by omega)
  have hN0 : 0 < 2 * 2 ^ m := by positivity
  have hb : (xs.size.toUInt64 / (2 * UInt64.ofNat (2 ^ m))).toNat = b := by
    rw [UInt64.toNat_div, size_toUInt64 xs (by omega), hN, hsz, Nat.mul_div_cancel_left _ hN0]
  have htw : (LeanExe.build (UInt64.ofNat (2 ^ m) / 2) fun t =>
      Library.Numerics.Fourier.twiddleWith Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi (UInt64.ofNat (2 ^ m)) t) = table m := rfl
  have hblk : ∀ c < b, massOk (blockOf xs (2 ^ m) c) 0 (blockOf xs (2 ^ m) c).size.toUInt64 = true :=
    fun c hc => by
      have : 2 * 2 ^ m * c + 2 * 2 ^ m ≤ 2 * 2 ^ m * b := by nlinarith
      rw [← massOk_block xs (2 ^ m) c (by omega)]
      exact hok c hc
  have hloop := (batch_ok xs m b (by omega) (by omega) _ hb).mpr hok
  unfold ifftBatch ifftBatchWith
  simp only []
  rw [batch_accepts xs m b hm hsz hs hb0, Bool.true_and, ite_eq_left hloop, loop_eq_foldl, hb,
    levels_pow m (by omega), htw]
  rw [hsz]
  refine outer_loop (2 * 2 ^ m) b hN0 (fun c => ifft (blockOf xs (2 ^ m) c)) _ ?_ _
    (by rw [build_size, ← hsz, size_toUInt64 xs (by omega)]) (by rw [build_size, hN])
    (by rw [build_size, hN])
  intro K hK out A B hout hA hB
  have hKb : 2 * 2 ^ m * K + 2 * 2 ^ m ≤ 2 * 2 ^ m * b := by nlinarith
  have hlt : 2 * 2 ^ m * K + 2 * 2 ^ m < 2 ^ 62 := by
    have := hKb; rw [← hsz] at this; omega
  have hK62 : K < 2 ^ 62 := by nlinarith
  have hbase : (2 * UInt64.ofNat (2 ^ m) * UInt64.ofNat K).toNat = 2 * 2 ^ m * K := by
    rw [UInt64.toNat_mul, hN, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  set blk := blockOf xs (2 ^ m) K with hblkdef
  have hbs : blk.size = 2 * 2 ^ m := blockOf_size _ _ _
  obtain ⟨hgs, hgg⟩ := ifft_get blk m hbs (by omega) (hblk K hK)
  have hcs : (core (conj blk) m).size = 2 * 2 ^ m := by
    rw [core, bufs_size _ _ _ (by rw [copy, build_size]) m, hN]
  simp only []
  rw [loadConj_eq xs m K hm _ hbase hlt.le A hA]
  obtain ⟨junk, hj, hr⟩ := stage_loop_pair (table m) (UInt64.ofNat (2 ^ m))
    (copy (conj blk) m) B (by rw [copy, build_size]) (by rw [hN, hB]) m (by omega)
  rw [hr, show bufs (table m) (UInt64.ofNat (2 ^ m)) (copy (conj blk) m) m = core (conj blk) m
    from rfl]
  obtain ⟨hs1, hg1⟩ := loop_store_map (2 * UInt64.ofNat (2 ^ m))
    (2 * UInt64.ofNat (2 ^ m) * UInt64.ofNat K) (fun i y => if i % 2 == 0 then
      y / (UInt64.ofNat (2 ^ m)).toFloat else -y / (UInt64.ofNat (2 ^ m)).toFloat)
    (core (conj blk) m) out (by rw [hbase, hN, hout]; exact hKb) (by rw [hout, ← hsz]; omega)
  refine ⟨core (conj blk) m, junk, hcs, by rw [hj, hN], rfl, ?_, fun i hi => ?_⟩
  · rw [storeScaled, hs1, hout]
  · rw [storeScaled, hg1 i (by rw [hout]; exact hi), hbase, hN]
    by_cases h : 2 * 2 ^ m * K ≤ i ∧ i < 2 * 2 ^ m * K + 2 * 2 ^ m
    · rw [ite_eq_left h, ite_eq_left h, hgg _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Each block of `ifftBatch` of `2 · 2 ^ m · b` floats whose signals pass is `ifft` of its signal,
float for float. -/
theorem ifftBatch_eq (xs : Array Float) (m b : ℕ) (hm : m < 30) (hsz : xs.size = 2 * 2 ^ m * b)
    (hs : xs.size < 2 ^ 62)
    (hok : ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true)
    (c : ℕ) (hc : c < b) (j : ℕ) (hj : j < 2 * 2 ^ m) :
    (ifftBatch (UInt64.ofNat (2 ^ m)) xs)[2 * 2 ^ m * c + j]! =
      (ifft (blockOf xs (2 ^ m) c))[j]! := by
  have hN0 : 0 < 2 * 2 ^ m := by positivity
  have hi : 2 * 2 ^ m * c + j < xs.size := by rw [hsz]; nlinarith
  rw [(ifftBatch_get xs m b hm hsz hs (by omega) hok).2 _ hi]
  have hq : (2 * 2 ^ m * c + j) / (2 * 2 ^ m) = c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hN0, Nat.div_eq_of_lt hj, zero_add]
  have hr : (2 * 2 ^ m * c + j) % (2 * 2 ^ m) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [hq, hr]

end Library.Numerics.Fourier.Fft
