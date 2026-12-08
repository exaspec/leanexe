module

public import Library.Numerics.Fourier.Fft.Master

@[expose] public section

/-!
The batched transform `fftBatch n xs` in terms of `fft`.  `blockOf xs n c` is signal `c` of `xs`,
the floats `2 n c` to `2 n (c + 1) - 1`, and the program's test of that signal is `massOk` of
`blockOf xs n c` (`massOk_block`).  `batch_ok` states that the program's loop of tests passes
exactly when every signal passes.  For `n = 2 ^ m` and an array of `2 n b` floats, `b > 0`, whose
signals pass, `fftBatch_get` states that float `i` of the result is float `i mod 2 n` of `fft` of
signal `i / 2 n`, so that each block of the result is `fft` of its signal, float for float
(`fftBatch_eq`).

The proof is an induction over the outer loop, one step per signal.  `loadBlock` writes the
bit-reversed copy of the signal into the first spare buffer, which `loadBlock_eq` identifies with
`copy` of the signal; `stage_loop_pair` runs the stages on the two spare buffers and keeps the size
of the second; and `loop_store` writes the result into its block of the output, leaving the other
floats.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open Library.Numerics.Reductions.Binary64 (loop_eq_foldl)

/-- Signal `c` of `xs` for transforms of `n` complex values: floats `2 n c` to `2 n (c + 1) - 1`. -/
def blockOf (xs : Array Float) (n c : ℕ) : Array Float :=
  Array.ofFn (n := 2 * n) fun j => xs[2 * n * c + j.val]!

theorem blockOf_size (xs : Array Float) (n c : ℕ) : (blockOf xs n c).size = 2 * n := by
  simp [blockOf]

theorem blockOf_get (xs : Array Float) (n c j : ℕ) (hj : j < 2 * n) :
    (blockOf xs n c)[j]! = xs[2 * n * c + j]! := by
  simp [blockOf, hj]

/-- The test of signal `c` of `xs` is the test of `blockOf xs n c`. -/
theorem massOk_block (xs : Array Float) (n c : ℕ) (h : 2 * n * c + 2 * n < 2 ^ 64) :
    massOk xs (UInt64.ofNat (2 * n * c)) (UInt64.ofNat (2 * n)) =
      massOk (blockOf xs n c) 0 (blockOf xs n c).size.toUInt64 := by
  have hf : absFold xs (2 * n * c) (2 * n) = absFold (blockOf xs n c) 0 (2 * n) := by
    unfold absFold
    refine List.foldl_ext _ _ _ fun s i hi => ?_
    rw [zero_add, blockOf_get xs n c i (List.mem_range.mp hi)]
  rw [blockOf_size, show (0 : UInt64) = UInt64.ofNat 0 from rfl,
    show (2 * n).toUInt64 = UInt64.ofNat (2 * n) from rfl, massOk_eq, massOk_eq,
    absSum_eq xs _ _ h, absSum_eq _ 0 _ (by omega), hf]

/-- The loop of tests in `fftBatchWith` for `n = 2 ^ m` and `b` signals passes if and only if
every signal passes. -/
theorem batch_ok (xs : Array Float) (m b : ℕ) (hm : m < 62) (hb : 2 * 2 ^ m * b < 2 ^ 64)
    (cnt : UInt64) (hcnt : cnt.toNat = b) :
    (LeanExe.loop cnt true fun c ok =>
      ok && massOk xs (2 * UInt64.ofNat (2 ^ m) * c) (2 * UInt64.ofNat (2 ^ m))) = true ↔
    ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true := by
  have hN := two_pow_toNat m hm
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  rw [loop_eq_foldl, hcnt]
  have hstep : ∀ c < b,
      massOk xs (2 * UInt64.ofNat (2 ^ m) * UInt64.ofNat c) (2 * UInt64.ofNat (2 ^ m)) =
        massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) := by
    intro c hc
    have hc' : 2 * 2 ^ m * c < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hc.le) hb
    have hc1 : c < 2 ^ 64 := by
      have : c ≤ 2 * 2 ^ m * c := Nat.le_mul_of_pos_left c (by positivity)
      omega
    congr 1
    · apply UInt64.toNat.inj
      rw [UInt64.toNat_mul, hN, toNat_ofNat_lt hc1, toNat_ofNat_lt hc']
      exact Nat.mod_eq_of_lt hc'
    · apply UInt64.toNat.inj
      rw [hN, toNat_ofNat_lt (by omega)]
  clear hcnt
  induction b with
  | zero => simp
  | succ K ih =>
    have hK : 2 * 2 ^ m * K < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ K)) hb
    have ih' := ih hK fun c hc => hstep c (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.and_eq_true,
      hstep K (by omega)]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact ih'.mp h1 c hc
      · exact h2
    · intro h
      exact ⟨ih'.mpr fun c hc => h c (by omega), h K (by omega)⟩

/-- The index of the bit-reversed copy as a natural number. -/
theorem reverse_index (m q c : ℕ) (hm : m < 62) (hq : q < 2 ^ m) (hc : c < 2) :
    (2 * reverse (UInt64.ofNat m) (UInt64.ofNat (2 * q + c) / 2) +
      UInt64.ofNat (2 * q + c) % 2).toNat = 2 * Exact.bitrev m q + c := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hr := Exact.bitrev_lt m q
  have hq2 : UInt64.ofNat (2 * q + c) / 2 = UInt64.ofNat q := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_div, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  rw [hq2, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod,
    reverse_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat]
  omega

/-- `loadBlock` of the signal at float `2 · 2 ^ m · c` is `copy` of that signal. -/
theorem loadBlock_eq (xs : Array Float) (m c : ℕ) (hm : m < 30) (base : UInt64)
    (hbase : base.toNat = 2 * 2 ^ m * c) (hc : 2 * 2 ^ m * c + 2 * 2 ^ m ≤ 2 ^ 62)
    (dst : Array Float) (hd : dst.size = 2 * 2 ^ m) :
    loadBlock xs (UInt64.ofNat m) (UInt64.ofNat (2 ^ m)) base dst =
      copy (blockOf xs (2 ^ m) c) m := by
  have hp : 2 ^ m < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hm
  have hN := two_pow_toNat m (by omega)
  obtain ⟨hs, hg⟩ := loop_set (2 * UInt64.ofNat (2 ^ m)) dst
    (fun i => xs[(base + (2 * reverse (UInt64.ofNat m) (i / 2) + i % 2)).toNat]!)
    (by rw [hN, hd])
  unfold loadBlock
  apply array_ext_get
  · rw [hs, hd, copy, build_size, hN]
  · intro j hj
    rw [hs, hd] at hj
    rw [hg j (by rw [hN]; exact hj)]
    have hj' := hj
    have hq : j / 2 < 2 ^ m := by omega
    have hjj : j = 2 * (j / 2) + j % 2 := by omega
    have hcopy := copy_get (blockOf xs (2 ^ m) c) m (j / 2) (j % 2) (by omega) hq (by omega)
    rw [← hjj] at hcopy
    have hr := Exact.bitrev_lt m (j / 2)
    rw [show copy (blockOf xs (2 ^ m) c) m = LeanExe.build (2 * UInt64.ofNat (2 ^ m)) (fun i =>
        (blockOf xs (2 ^ m) c)[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]!) from rfl,
      hcopy, blockOf_get xs (2 ^ m) c _ (by omega)]
    congr 1
    have hi := reverse_index m (j / 2) (j % 2) (by omega) hq (by omega)
    rw [← hjj] at hi
    rw [UInt64.toNat_add, hi, hbase]
    have : 2 * Exact.bitrev m (j / 2) + j % 2 < 2 * 2 ^ m := by omega
    omega

/-- The loop of the stages, with the size of its second buffer. -/
theorem stage_loop_pair (tw : Array (Float × Float)) (n : UInt64) (a z : Array Float)
    (ha : a.size = (2 * n).toNat) (hz : z.size = (2 * n).toNat) (m : ℕ) (hm : m < 2 ^ 64) :
    ∃ junk : Array Float, junk.size = (2 * n).toNat ∧
      (LeanExe.loop (UInt64.ofNat m) (a, z) fun s st => (stageInto tw n s st.1 st.2, st.1)) =
        (bufs tw n a m, junk) := by
  rw [loop_eq_foldl, toNat_ofNat_lt hm]
  induction m with
  | zero => exact ⟨z, hz, rfl⟩
  | succ K ih =>
    obtain ⟨junk, hj, h⟩ := ih (by omega)
    refine ⟨bufs tw n a K, bufs_size tw n a ha K, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h]
    simp only
    rw [stageInto_eq tw n _ _ junk hj]
    rfl

/-- A loop that writes `src` into `out` from float `base` on. -/
theorem loop_store (N base : UInt64) (src out : Array Float) (hb : base.toNat + N.toNat ≤ out.size)
    (hs : out.size < 2 ^ 63) :
    (LeanExe.loop N out fun i o => o.set! (base + i).toNat src[i.toNat]!).size = out.size ∧
    ∀ idx < out.size, (LeanExe.loop N out fun i o => o.set! (base + i).toNat src[i.toNat]!)[idx]! =
      if base.toNat ≤ idx ∧ idx < base.toNat + N.toNat then src[idx - base.toNat]! else out[idx]! := by
  rw [loop_eq_foldl]
  suffices hK : ∀ K ≤ N.toNat,
      ((List.range K).foldl (fun o i => o.set! (base + UInt64.ofNat i).toNat
        src[(UInt64.ofNat i).toNat]!) out).size = out.size ∧
      ∀ idx < out.size, ((List.range K).foldl (fun o i => o.set! (base + UInt64.ofNat i).toNat
        src[(UInt64.ofNat i).toNat]!) out)[idx]! =
        if base.toNat ≤ idx ∧ idx < base.toNat + K then src[idx - base.toNat]! else out[idx]! by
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
      src[(UInt64.ofNat i).toNat]!) out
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

/-- The tests of `fftBatchWith` on `n` and the length for `n = 2 ^ m` and `2 · 2 ^ m · b` floats,
`b > 0`. -/
theorem batch_accepts (xs : Array Float) (m b : ℕ) (hm : m < 30) (hsz : xs.size = 2 * 2 ^ m * b)
    (hs : xs.size < 2 ^ 62) (hb : 0 < b) :
    ((1 : UInt64) <<< levels (UInt64.ofNat (2 ^ m)) == UInt64.ofNat (2 ^ m) &&
      xs.size.toUInt64 % (2 * UInt64.ofNat (2 ^ m)) == 0 && xs.size.toUInt64 != 0) = true := by
  have hN := two_pow_toNat m (by omega)
  have hpos : 0 < xs.size := by rw [hsz]; positivity
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨by rw [levels_pow m (by omega), one_shiftLeft m (by omega)], ?_⟩, ?_⟩
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_mod, size_toUInt64 xs (by omega), hN, hsz]
    simp
  · intro h0
    have h1 := congrArg UInt64.toNat h0
    rw [size_toUInt64 xs (by omega)] at h1
    simp only [UInt64.reduceToNat] at h1
    omega

/-- An outer loop over `b` blocks of `N` floats whose step `K` writes `F K` into block `K` of the
first component and keeps two spare arrays of `N` floats leaves `F (i / N)` at float `i`. -/
theorem outer_loop (N b : ℕ) (hN : 0 < N) (F : ℕ → Array Float)
    (step : Array Float × Array Float × Array Float → ℕ → Array Float × Array Float × Array Float)
    (hstep : ∀ K < b, ∀ out A B : Array Float, out.size = N * b → A.size = N → B.size = N →
      ∃ A' B' : Array Float, A'.size = N ∧ B'.size = N ∧ (step (out, A, B) K).2 = (A', B') ∧
        (step (out, A, B) K).1.size = N * b ∧ ∀ i < N * b, (step (out, A, B) K).1[i]! =
          if N * K ≤ i ∧ i < N * K + N then (F K)[i - N * K]! else out[i]!)
    (init : Array Float × Array Float × Array Float) (h1 : init.1.size = N * b)
    (h2 : init.2.1.size = N) (h3 : init.2.2.size = N) :
    ((List.range b).foldl step init).1.size = N * b ∧ ∀ i < N * b,
      ((List.range b).foldl step init).1[i]! = (F (i / N))[i % N]! := by
  suffices hK : ∀ K ≤ b, ∃ A B : Array Float, A.size = N ∧ B.size = N ∧
      ((List.range K).foldl step init).2 = (A, B) ∧ ((List.range K).foldl step init).1.size = N * b ∧
      ∀ i < N * b, ((List.range K).foldl step init).1[i]! =
        if i / N < K then (F (i / N))[i % N]! else init.1[i]! by
    obtain ⟨_, _, _, _, _, hs, hg⟩ := hK b le_rfl
    refine ⟨hs, fun i hi => ?_⟩
    rw [hg i hi, ite_eq_left (by rw [Nat.div_lt_iff_lt_mul hN]; rw [mul_comm] at hi; exact hi)]
  intro K
  induction K with
  | zero => exact fun _ => ⟨init.2.1, init.2.2, h2, h3, rfl, h1, fun i _ => by simp⟩
  | succ K ih =>
    intro hK
    obtain ⟨A, B, hA, hB, hAB, hs, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range K).foldl step init
    have hst : st = (st.1, A, B) := by rw [← hAB]
    rw [hst]
    obtain ⟨A', B', hA', hB', hAB', hs', hg'⟩ := hstep K (by omega) st.1 A B hs hA hB
    refine ⟨A', B', hA', hB', hAB', hs', fun i hi => ?_⟩
    rw [hg' i hi]
    by_cases hb : N * K ≤ i ∧ i < N * K + N
    · have hq : i / N = K :=
        Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hb.1) (by rw [add_mul, one_mul, mul_comm]; exact hb.2)
      rw [ite_eq_left hb, ite_eq_left (show i / N < K + 1 by omega), hq,
        show i - N * K = i % N by rw [Nat.mod_eq_sub_mul_div, hq, mul_comm]]
    · rw [ite_eq_right hb, hg i hi]
      have hne : i / N ≠ K := by
        intro hq
        apply hb
        have h1 := Nat.div_add_mod i N
        rw [hq] at h1
        have h2 := Nat.mod_lt i hN
        constructor <;> omega
      by_cases hl : i / N < K
      · rw [ite_eq_left hl, ite_eq_left (show i / N < K + 1 by omega)]
      · rw [ite_eq_right hl, ite_eq_right (show ¬ i / N < K + 1 by omega)]

/-- `fftBatch` of `2 · 2 ^ m · b` floats whose signals pass: float `i` of the result is float
`i mod 2 n` of `fft` of signal `i / 2 n`, `n = 2 ^ m`. -/
theorem fftBatch_get (xs : Array Float) (m b : ℕ) (hm : m < 30) (hsz : xs.size = 2 * 2 ^ m * b)
    (hs : xs.size < 2 ^ 62) (hb0 : 0 < b)
    (hok : ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true) :
    (fftBatch (UInt64.ofNat (2 ^ m)) xs).size = xs.size ∧ ∀ i < xs.size,
      (fftBatch (UInt64.ofNat (2 ^ m)) xs)[i]! =
        (fft (blockOf xs (2 ^ m) (i / (2 * 2 ^ m))))[i % (2 * 2 ^ m)]! := by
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
  have hfsize : ∀ c < b, (fft (blockOf xs (2 ^ m) c)).size = 2 * 2 ^ m := fun c hc =>
    fftWith_size _ _ _ m (blockOf_size xs _ c) (by omega) (hblk c hc)
  have hloop := (batch_ok xs m b (by omega) (by omega) _ hb).mpr hok
  unfold fftBatch fftBatchWith
  simp only []
  rw [batch_accepts xs m b hm hsz hs hb0, Bool.true_and, ite_eq_left hloop, loop_eq_foldl, hb,
    levels_pow m (by omega), htw]
  rw [hsz]
  refine outer_loop (2 * 2 ^ m) b hN0 (fun c => fft (blockOf xs (2 ^ m) c)) _ ?_ _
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
  simp only []
  rw [loadBlock_eq xs m K hm _ hbase hlt.le A hA]
  obtain ⟨junk, hj, hr⟩ := stage_loop_pair (table m) (UInt64.ofNat (2 ^ m))
    (copy (blockOf xs (2 ^ m) K) m) B (by rw [copy, build_size]) (by rw [hN, hB]) m (by omega)
  rw [hr, ← fft_eq_bufs (blockOf xs (2 ^ m) K) m (blockOf_size xs _ K) (by omega) (hblk K hK)]
  obtain ⟨hs1, hg1⟩ := loop_store (2 * UInt64.ofNat (2 ^ m)) (2 * UInt64.ofNat (2 ^ m) *
    UInt64.ofNat K) (fft (blockOf xs (2 ^ m) K)) out (by rw [hbase, hN, hout]; exact hKb)
    (by rw [hout, ← hsz]; omega)
  refine ⟨fft (blockOf xs (2 ^ m) K), junk, hfsize K hK, by rw [hj, hN], rfl, ?_, fun i hi => ?_⟩
  · rw [storeBlock, hs1, hout]
  · rw [storeBlock, hg1 i (by rw [hout]; exact hi), hbase, hN]

/-- Each block of `fftBatch` of `2 · 2 ^ m · b` floats whose signals pass is `fft` of its signal,
float for float. -/
theorem fftBatch_eq (xs : Array Float) (m b : ℕ) (hm : m < 30) (hsz : xs.size = 2 * 2 ^ m * b)
    (hs : xs.size < 2 ^ 62)
    (hok : ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true)
    (c : ℕ) (hc : c < b) (j : ℕ) (hj : j < 2 * 2 ^ m) :
    (fftBatch (UInt64.ofNat (2 ^ m)) xs)[2 * 2 ^ m * c + j]! = (fft (blockOf xs (2 ^ m) c))[j]! := by
  have hN0 : 0 < 2 * 2 ^ m := by positivity
  have hi : 2 * 2 ^ m * c + j < xs.size := by rw [hsz]; nlinarith
  rw [(fftBatch_get xs m b hm hsz hs (by omega) hok).2 _ hi]
  have hq : (2 * 2 ^ m * c + j) / (2 * 2 ^ m) = c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hN0, Nat.div_eq_of_lt hj, zero_add]
  have hr : (2 * 2 ^ m * c + j) % (2 * 2 ^ m) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [hq, hr]

end Library.Numerics.Fourier.Fft
