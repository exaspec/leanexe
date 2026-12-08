module

public import Library.Numerics.Fourier.Fft.Program
public import Library.Numerics.Fourier.Fft.Exact
public import Library.Numerics.Reductions.Binary64
public import LeanExe.Dialect.ArrayLemmas
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The schedule of `fftWith` in natural numbers.  `levels_pow` and `reverse_toNat` state the loop
count and the bit reversal of the program, `fftWith_reject` the empty result for an array whose
length is not `2 · 2 ^ m`, and `fftWith_eq` the result for an array of `2 · 2 ^ m` floats that
`massOk` accepts as `bufs tw n a m`: the array that `m` stages build from the bit-reversed copy
`a`, each stage from the array before it by `entry`.  `stageInto_eq` shows that a stage, which
writes every float of its second buffer, builds that array whatever the buffer held.  `entry_block`
states the two floats of a position in the form of `Exact.stage_block`: position `e 2 ^ s + K` of
block `B` combines positions `K` of blocks `2 B` and `2 B + 1` with the table entry
`K 2 ^ (m - 1 - s)`.
-/

namespace Library.Numerics.Fourier.Fft

open LeanExe.Dialect Library.Numerics.Reductions.Binary64

theorem toNat_ofNat_lt {k : ℕ} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)

theorem one_shiftLeft (s : ℕ) (hs : s < 64) :
    (1 : UInt64) <<< UInt64.ofNat s = UInt64.ofNat (2 ^ s) := by
  have hp : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hs
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq,
    toNat_ofNat_lt hp]
  simp only [UInt64.reduceToNat, one_mul]
  exact Nat.mod_eq_of_lt hp

/-! ### The loop count and the bit reversal -/

theorem levels_foldl (m : ℕ) (hm : m < 64) (K : ℕ) (hK : K ≤ 64) :
    (List.range K).foldl (fun acc i =>
      if (1 : UInt64) <<< UInt64.ofNat i < UInt64.ofNat (2 ^ m) then acc + 1 else acc) 0 =
      UInt64.ofNat (min K m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      one_shiftLeft K (by omega)]
    have hpm : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hm
    have hpK : 2 ^ K < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt : (UInt64.ofNat (2 ^ K) < UInt64.ofNat (2 ^ m)) ↔ K < m := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt hpK, toNat_ofNat_lt hpm]
      exact Nat.pow_lt_pow_iff_right (by norm_num)
    by_cases h : K < m
    · rw [ite_eq_left (hlt.mpr h)]
      apply UInt64.toNat.inj
      rw [UInt64.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      simp only [UInt64.reduceToNat]
      omega
    · rw [ite_eq_right (fun h' => h (hlt.mp h'))]
      congr 1
      omega

/-- The loop count of a transform of `2 ^ m` values. -/
theorem levels_pow (m : ℕ) (hm : m < 64) : levels (UInt64.ofNat (2 ^ m)) = UInt64.ofNat m := by
  unfold levels
  rw [loop_eq_foldl, show (64 : UInt64).toNat = 64 from rfl, levels_foldl m hm 64 le_rfl,
    min_eq_right (by omega)]

theorem reverse_foldl (q : UInt64) (K : ℕ) (hK : K < 64) :
    ((List.range K).foldl (fun r b => 2 * r + (q >>> UInt64.ofNat b) % 2) (0 : UInt64)).toNat =
      Exact.bitrev K q.toNat := by
  induction K with
  | zero => simp [Exact.bitrev]
  | succ K ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hr := ih (by omega)
    have hlt := Exact.bitrev_lt K q.toNat
    have h62 : 2 ^ K ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Exact.bitrev, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_shiftRight,
      toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (show K < 64 by omega), Nat.shiftRight_eq_div_pow,
      hr]
    simp only [UInt64.reduceToNat]
    generalize Exact.bitrev K q.toNat = r at hlt ⊢
    generalize q.toNat / 2 ^ K = d
    have : d % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

/-- The bit reversal of the program is `Exact.bitrev`. -/
theorem reverse_toNat (m q : UInt64) (hm : m.toNat < 64) :
    (reverse m q).toNat = Exact.bitrev m.toNat q.toNat := by
  unfold reverse
  rw [loop_eq_foldl]
  exact reverse_foldl q m.toNat hm

/-! ### A stage -/

theorem array_ext_get {α : Type} [Inhabited α] (a b : Array α) (hs : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b :=
  Array.ext hs fun i h1 h2 => by
    have := h i h1
    rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

/-- A loop that writes `g i` at every index `i < N` of an array of at least `N` elements. -/
theorem loop_set (N : UInt64) (dst : Array Float) (g : UInt64 → Float) (hN : N.toNat ≤ dst.size) :
    (LeanExe.loop N dst fun i out => out.set! i.toNat (g i)).size = dst.size ∧
    ∀ j < N.toNat, (LeanExe.loop N dst fun i out => out.set! i.toNat (g i))[j]! =
      g (UInt64.ofNat j) := by
  rw [loop_eq_foldl]
  have hN64 := N.toNat_lt
  suffices hK : ∀ K ≤ N.toNat,
      ((List.range K).foldl (fun acc i => acc.set! (UInt64.ofNat i).toNat (g (UInt64.ofNat i)))
        dst).size = dst.size ∧
      ∀ j < dst.size, ((List.range K).foldl
        (fun acc i => acc.set! (UInt64.ofNat i).toNat (g (UInt64.ofNat i))) dst)[j]! =
        if j < K then g (UInt64.ofNat j) else dst[j]! by
    obtain ⟨hs, hg⟩ := hK N.toNat le_rfl
    exact ⟨hs, fun j hj => by rw [hg j (by omega), ite_eq_left hj]⟩
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toNat_ofNat_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)]
    set acc := (List.range K).foldl
      (fun acc i => acc.set! (UInt64.ofNat i).toNat (g (UInt64.ofNat i))) dst
    refine ⟨by simp [hs], fun j hj => ?_⟩
    rw [get_set acc K _ j (by rw [hs]; omega)]
    by_cases hjK : j = K
    · rw [ite_eq_left hjK, ite_eq_left (show j < K + 1 by omega), hjK]
    · rw [ite_eq_right hjK, hg j hj]
      by_cases hjl : j < K
      · rw [ite_eq_left hjl, ite_eq_left (show j < K + 1 by omega)]
      · rw [ite_eq_right hjl, ite_eq_right (show ¬ j < K + 1 by omega)]

/-- A stage builds its array from `cur`, whatever its second buffer held. -/
theorem stageInto_eq (tw : Array (Float × Float)) (n s : UInt64) (cur dst : Array Float)
    (hd : dst.size = (2 * n).toNat) :
    stageInto tw n s cur dst = LeanExe.build (2 * n) (entry tw n s cur) := by
  obtain ⟨hs, hg⟩ := loop_set (2 * n) dst (entry tw n s cur) hd.ge
  apply array_ext_get
  · rw [build_size]
    exact hs.trans hd
  · intro i hi
    have hi' : i < (2 * n).toNat := by rw [← hd, ← hs]; exact hi
    rw [build_get hi']
    exact hg i hi'

/-- The buffers of a transform of `n` values: the bit-reversed copy `a`, then the array of each
stage, built from the one before. -/
def bufs (tw : Array (Float × Float)) (n : UInt64) (a : Array Float) : ℕ → Array Float
  | 0 => a
  | s + 1 => LeanExe.build (2 * n) (entry tw n (UInt64.ofNat s) (bufs tw n a s))

theorem bufs_size (tw : Array (Float × Float)) (n : UInt64) (a : Array Float)
    (ha : a.size = (2 * n).toNat) (s : ℕ) : (bufs tw n a s).size = (2 * n).toNat := by
  cases s with
  | zero => exact ha
  | succ s => exact build_size _ _

/-- The loop of the stages: after `m` stages the first buffer is `bufs tw n a m`. -/
theorem stage_loop (tw : Array (Float × Float)) (n : UInt64) (a z : Array Float)
    (ha : a.size = (2 * n).toNat) (hz : z.size = (2 * n).toNat) (m : ℕ) (hm : m < 2 ^ 64) :
    (LeanExe.loop (UInt64.ofNat m) (a, z) fun s st => (stageInto tw n s st.1 st.2, st.1)).1 =
      bufs tw n a m := by
  rw [loop_eq_foldl, toNat_ofNat_lt hm]
  suffices h : ∀ K, ∃ junk : Array Float, junk.size = (2 * n).toNat ∧
      (List.range K).foldl (fun st i =>
        (stageInto tw n (UInt64.ofNat i) st.1 st.2, st.1)) (a, z) = (bufs tw n a K, junk) by
    obtain ⟨junk, _, h⟩ := h m
    rw [h]
  intro K
  induction K with
  | zero => exact ⟨z, hz, rfl⟩
  | succ K ih =>
    obtain ⟨junk, hj, h⟩ := ih
    refine ⟨bufs tw n a K, bufs_size tw n a ha K, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h]
    simp only
    rw [stageInto_eq tw n _ _ junk hj]
    rfl

/-! ### Accepted and rejected lengths -/

theorem half_size (xs : Array Float) (h : xs.size < 2 ^ 64) :
    (xs.size.toUInt64 / 2).toNat = xs.size / 2 := by
  rw [UInt64.toNat_div, size_toUInt64 xs h]
  rfl

/-- The program's test of the length accepts an array of `2 · 2 ^ m` floats. -/
theorem accepts (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62) :
    (xs.size.toUInt64 == 2 * (xs.size.toUInt64 / 2) &&
      (1 : UInt64) <<< levels (xs.size.toUInt64 / 2) == xs.size.toUInt64 / 2) = true := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have hn : xs.size.toUInt64 / 2 = UInt64.ofNat (2 ^ m) := by
    apply UInt64.toNat.inj
    rw [half_size xs hs, toNat_ofNat_lt (by omega)]
    omega
  rw [hn, levels_pow m (by omega)]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨UInt64.toNat.inj ?_, one_shiftLeft m (by omega)⟩
  rw [size_toUInt64 xs hs, UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat]
  omega

/-- The program's test of the length rejects every other array. -/
theorem rejects (xs : Array Float) (hs : xs.size < 2 ^ 64) (h : ∀ m : ℕ, xs.size ≠ 2 * 2 ^ m) :
    (xs.size.toUInt64 == 2 * (xs.size.toUInt64 / 2) &&
      (1 : UInt64) <<< levels (xs.size.toUInt64 / 2) == xs.size.toUInt64 / 2) = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  have hn := half_size xs hs
  have e1 := congrArg UInt64.toNat h1
  have e2 := congrArg UInt64.toNat h2
  rw [size_toUInt64 xs hs, UInt64.toNat_mul, hn] at e1
  simp only [UInt64.reduceToNat] at e1
  rw [UInt64.toNat_shiftLeft, hn, Nat.shiftLeft_eq] at e2
  simp only [UInt64.reduceToNat, one_mul] at e2
  have hj : 2 ^ ((levels (xs.size.toUInt64 / 2)).toNat % 64) < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mod_eq_of_lt hj] at e2
  exact h ((levels (xs.size.toUInt64 / 2)).toNat % 64) (by omega)

/-- `fftWith`: the tests of the length and of `massOk`, then `coreWith`. -/
theorem fftWith_def (inv half : Array UInt64) (xs : Array Float) :
    fftWith inv half xs =
      if ((xs.size.toUInt64 == 2 * (xs.size.toUInt64 / 2) &&
          (1 : UInt64) <<< levels (xs.size.toUInt64 / 2) == xs.size.toUInt64 / 2) &&
          massOk xs 0 xs.size.toUInt64) = true then
        coreWith inv half xs (xs.size.toUInt64 / 2) (levels (xs.size.toUInt64 / 2))
      else #[] := rfl

/-- `coreWith` for `2 ^ m` values is the last buffer of the transform. -/
theorem coreWith_eq (inv half : Array UInt64) (xs : Array Float) (m : ℕ) (hm : m < 62) :
    coreWith inv half xs (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) =
      bufs (LeanExe.build (UInt64.ofNat (2 ^ m) / 2) fun t =>
          Library.Numerics.Fourier.twiddleWith inv half (UInt64.ofNat (2 ^ m)) t)
        (UInt64.ofNat (2 ^ m))
        (LeanExe.build (2 * UInt64.ofNat (2 ^ m)) fun i =>
          xs[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]!) m :=
  stage_loop _ _ _ _ (by rw [build_size]) (by rw [build_size]) m (by
    have : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
    omega)

/-- An array whose length is not `2 · 2 ^ m` gives the empty array. -/
theorem fftWith_reject (inv half : Array UInt64) (xs : Array Float) (hs : xs.size < 2 ^ 64)
    (h : ∀ m : ℕ, xs.size ≠ 2 * 2 ^ m) : fftWith inv half xs = #[] := by
  rw [fftWith_def, rejects xs hs h, Bool.false_and]
  rfl

/-- An array that `massOk` rejects gives the empty array. -/
theorem fftWith_reject_mass (inv half : Array UInt64) (xs : Array Float)
    (h : massOk xs 0 xs.size.toUInt64 = false) : fftWith inv half xs = #[] := by
  rw [fftWith_def, h, Bool.and_false]
  rfl

/-- An array of `2 · 2 ^ m` floats that `massOk` accepts gives the last buffer of the transform of
`2 ^ m` values. -/
theorem fftWith_eq (inv half : Array UInt64) (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m)
    (hm : m < 62) (hok : massOk xs 0 xs.size.toUInt64 = true) :
    fftWith inv half xs =
      bufs (LeanExe.build (UInt64.ofNat (2 ^ m) / 2) fun t =>
          Library.Numerics.Fourier.twiddleWith inv half (UInt64.ofNat (2 ^ m)) t)
        (UInt64.ofNat (2 ^ m))
        (LeanExe.build (2 * UInt64.ofNat (2 ^ m)) fun i =>
          xs[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]!) m := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have hn : xs.size.toUInt64 / 2 = UInt64.ofNat (2 ^ m) := by
    apply UInt64.toNat.inj
    rw [half_size xs hs, toNat_ofNat_lt (by omega)]
    omega
  rw [fftWith_def, accepts xs m hsz hm, hok, Bool.true_and, ite_eq_left rfl, hn,
    levels_pow m (by omega)]
  exact coreWith_eq inv half xs m hm

/-- An array of `2 · 2 ^ m` floats that `massOk` accepts gives `2 · 2 ^ m` floats. -/
theorem fftWith_size (inv half : Array UInt64) (xs : Array Float) (m : ℕ)
    (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62) (hok : massOk xs 0 xs.size.toUInt64 = true) :
    (fftWith inv half xs).size = 2 * 2 ^ m := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have h2n : (2 * UInt64.ofNat (2 ^ m)).toNat = 2 * 2 ^ m := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  rw [fftWith_eq inv half xs m hsz hm hok, bufs_size _ _ _ (by rw [build_size]) m, h2n]

/-- A nonempty result comes from an array of `2 · 2 ^ m` floats that `massOk` accepts. -/
theorem fftWith_nonempty (inv half : Array UInt64) (xs : Array Float) (hs : xs.size < 2 ^ 64)
    (h : fftWith inv half xs ≠ #[]) :
    (∃ m : ℕ, xs.size = 2 * 2 ^ m) ∧ massOk xs 0 xs.size.toUInt64 = true := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact h (fftWith_reject inv half xs hs hc)
  · by_contra hc
    exact h (fftWith_reject_mass inv half xs (by simpa using hc))

/-! ### The floats of a stage -/

/-- The UInt64 indices of `entry` for position `q = (2 B + e) 2 ^ s + K` of a transform of
`2 ^ (d + s + 1)` values, with `p = 2 B 2 ^ s + K` the butterfly's first position. -/
theorem entry_indices (d s B K e : ℕ) (hm : d + s + 1 < 62) (hK : K < 2 ^ s) (he : e < 2)
    (hq : (2 * B + e) * 2 ^ s + K < 2 ^ (d + s + 1)) :
    UInt64.ofNat ((2 * B + e) * 2 ^ s + K) / UInt64.ofNat (2 ^ s) % 2 = UInt64.ofNat e ∧
    UInt64.ofNat ((2 * B + e) * 2 ^ s + K) % UInt64.ofNat (2 ^ s) = UInt64.ofNat K ∧
    UInt64.ofNat (2 ^ (d + s + 1)) / (2 * UInt64.ofNat (2 ^ s)) = UInt64.ofNat (2 ^ d) ∧
    (UInt64.ofNat K * UInt64.ofNat (2 ^ d)).toNat = K * 2 ^ d ∧
    (2 * (UInt64.ofNat (2 * B * 2 ^ s + K) + UInt64.ofNat (2 ^ s))).toNat =
      2 * ((2 * B + 1) * 2 ^ s + K) ∧
    (2 * (UInt64.ofNat (2 * B * 2 ^ s + K) + UInt64.ofNat (2 ^ s)) + 1).toNat =
      2 * ((2 * B + 1) * 2 ^ s + K) + 1 ∧
    (2 * UInt64.ofNat (2 * B * 2 ^ s + K)).toNat = 2 * (2 * B * 2 ^ s + K) ∧
    (2 * UInt64.ofNat (2 * B * 2 ^ s + K) + 1).toNat = 2 * (2 * B * 2 ^ s + K) + 1 := by
  have h62 : 2 ^ (d + s + 1) ≤ 2 ^ 61 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 2 ^ s ≤ 2 ^ (d + s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : 2 ^ d ≤ 2 ^ (d + s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : 2 ^ (d + s + 1) = 2 ^ d * (2 * 2 ^ s) := by ring
  have hdiv : ((2 * B + e) * 2 ^ s + K) / 2 ^ s = 2 * B + e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hK, zero_add]
  have hmod : ((2 * B + e) * 2 ^ s + K) % 2 ^ s = K := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hK]
  have hKd : K * 2 ^ d < 2 ^ s * 2 ^ d := Nat.mul_lt_mul_of_pos_right hK (by positivity)
  have hsd : 2 ^ s * 2 ^ d ≤ 2 ^ (d + s + 1) := by rw [hsplit]; nlinarith [Nat.one_le_two_pow (n := s)]
  have hp1 : (2 * B + 1) * 2 ^ s + K ≤ (2 * B + e) * 2 ^ s + K + 2 ^ s := by
    have : (2 * B + 1) * 2 ^ s ≤ (2 * B + e) * 2 ^ s + 2 ^ s := by nlinarith
    omega
  have hp2 : (2 * B + 1) * 2 ^ s + K = 2 * B * 2 ^ s + K + 2 ^ s := by ring
  have hp3 : (2 * B + 1) * 2 ^ s + K < 2 ^ (d + s + 1) := by
    -- the two positions of a butterfly lie in one block of `2 ^ (s + 1)` positions
    have hblk : (2 * B + 1) * 2 ^ s + K < (2 * B + 2) * 2 ^ s := by nlinarith
    have hB : (2 * B + 2) * 2 ^ s ≤ 2 ^ (d + s + 1) := by
      have h1 : 2 * B + e < 2 ^ (d + 1) := by
        have : (2 * B + e) * 2 ^ s < 2 ^ (d + 1) * 2 ^ s := by
          rw [← pow_add, show d + 1 + s = d + s + 1 by omega]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      have h2 : 2 * B + 2 ≤ 2 ^ (d + 1) := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      calc (2 * B + 2) * 2 ^ s ≤ 2 ^ (d + 1) * 2 ^ s := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (d + s + 1) := by rw [← pow_add]; ring_nf
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_mod, UInt64.toNat_div, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
      hdiv, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hmod,
      toNat_ofNat_lt (by omega)]
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_div, UInt64.toNat_mul, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega), hsplit, Nat.mul_div_cancel _ (by positivity)]
  · rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [UInt64.toNat_mul, UInt64.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  · rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  · rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  · rw [UInt64.toNat_add, UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega

/-- The two floats of position `q = (2 B + e) 2 ^ s + K` after stage `s` of a transform of
`2 ^ (d + s + 1)` values: part `0` and part `1` of `u ± w v`, with `u` at `p = 2 B 2 ^ s + K`, `v`
at `p + 2 ^ s`, and `w = c - i s` from the table entry `(c, s)` of index `K 2 ^ d`. -/
theorem entry_block (tw : Array (Float × Float)) (cur : Array Float) (d s B K e : ℕ)
    (hm : d + s + 1 < 62) (hK : K < 2 ^ s) (he : e < 2)
    (hq : (2 * B + e) * 2 ^ s + K < 2 ^ (d + s + 1)) :
    entry tw (UInt64.ofNat (2 ^ (d + s + 1))) (UInt64.ofNat s) cur
        (UInt64.ofNat (2 * ((2 * B + e) * 2 ^ s + K))) =
      (if e = 0 then
        cur[2 * (2 * B * 2 ^ s + K)]! +
          (cur[2 * ((2 * B + 1) * 2 ^ s + K)]! * tw[K * 2 ^ d]!.1 +
            cur[2 * ((2 * B + 1) * 2 ^ s + K) + 1]! * tw[K * 2 ^ d]!.2)
      else
        cur[2 * (2 * B * 2 ^ s + K)]! -
          (cur[2 * ((2 * B + 1) * 2 ^ s + K)]! * tw[K * 2 ^ d]!.1 +
            cur[2 * ((2 * B + 1) * 2 ^ s + K) + 1]! * tw[K * 2 ^ d]!.2)) ∧
    entry tw (UInt64.ofNat (2 ^ (d + s + 1))) (UInt64.ofNat s) cur
        (UInt64.ofNat (2 * ((2 * B + e) * 2 ^ s + K) + 1)) =
      (if e = 0 then
        cur[2 * (2 * B * 2 ^ s + K) + 1]! +
          (cur[2 * ((2 * B + 1) * 2 ^ s + K) + 1]! * tw[K * 2 ^ d]!.1 -
            cur[2 * ((2 * B + 1) * 2 ^ s + K)]! * tw[K * 2 ^ d]!.2)
      else
        cur[2 * (2 * B * 2 ^ s + K) + 1]! -
          (cur[2 * ((2 * B + 1) * 2 ^ s + K) + 1]! * tw[K * 2 ^ d]!.1 -
            cur[2 * ((2 * B + 1) * 2 ^ s + K)]! * tw[K * 2 ^ d]!.2)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := entry_indices d s B K e hm hK he hq
  have h62 : 2 ^ (d + s + 1) ≤ 2 ^ 61 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq2 : UInt64.ofNat (2 * ((2 * B + e) * 2 ^ s + K)) / 2 =
      UInt64.ofNat ((2 * B + e) * 2 ^ s + K) := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_div, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have hq3 : UInt64.ofNat (2 * ((2 * B + e) * 2 ^ s + K) + 1) / 2 =
      UInt64.ofNat ((2 * B + e) * 2 ^ s + K) := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_div, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have hr2 : (UInt64.ofNat (2 * ((2 * B + e) * 2 ^ s + K)) % 2 == 0) = true := by
    rw [beq_iff_eq]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have hr3 : (UInt64.ofNat (2 * ((2 * B + e) * 2 ^ s + K) + 1) % 2 == 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [beq_iff_eq] at h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)] at this
    simp only [UInt64.reduceToNat] at this
    omega
  have hsh := one_shiftLeft s (by omega)
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · have hz : (UInt64.ofNat 0 == (0 : UInt64)) = true := rfl
    simp only [add_zero] at i1 i2 hq2 hq3 hr2 hr3 ⊢
    simp only [entry, hsh, hq2, hq3, i1, i2, i3, hz, hr2, hr3, i4, i5, i6, i7, i8,
      Bool.false_eq_true, ↓reduceIte, and_self]
  · have ho : (UInt64.ofNat 1 == (0 : UInt64)) = false := rfl
    have hsub : UInt64.ofNat ((2 * B + 1) * 2 ^ s + K) - UInt64.ofNat (2 ^ s) =
        UInt64.ofNat (2 * B * 2 ^ s + K) := by
      have hle : 2 ^ s ≤ (2 * B + 1) * 2 ^ s + K := by nlinarith
      have hb1 : (2 * B + 1) * 2 ^ s + K < 2 ^ 64 := by omega
      have hb2 : 2 ^ s < 2 ^ 64 := by omega
      have hb3 : 2 * B * 2 ^ s + K < 2 ^ 64 := by
        have : 2 * B * 2 ^ s ≤ (2 * B + 1) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        omega
      apply UInt64.toNat.inj
      rw [UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, toNat_ofNat_lt hb1, toNat_ofNat_lt hb2]
          exact hle),
        toNat_ofNat_lt hb1, toNat_ofNat_lt hb2, toNat_ofNat_lt hb3]
      have : (2 * B + 1) * 2 ^ s = 2 * B * 2 ^ s + 2 ^ s := by ring
      omega
    simp only [entry, hsh, hq2, hq3, i1, i2, i3, ho, hr2, hr3, hsub, i4, i5, i6, i7, i8,
      Bool.false_eq_true, ↓reduceIte, one_ne_zero, and_self]

/-- Float `c` of position `q` of the bit-reversed copy is float `c` of position `bitrev m q` of the
input. -/
theorem copy_get (xs : Array Float) (m q c : ℕ) (hm : m < 62) (hq : q < 2 ^ m) (hc : c < 2) :
    (LeanExe.build (2 * UInt64.ofNat (2 ^ m)) fun i =>
      xs[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]!)[2 * q + c]! =
      xs[2 * Exact.bitrev m q + c]! := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hr := Exact.bitrev_lt m q
  have h2n : (2 * UInt64.ofNat (2 ^ m)).toNat = 2 * 2 ^ m := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  rw [build_get (by rw [h2n]; omega)]
  congr 1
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

end Library.Numerics.Fourier.Fft
