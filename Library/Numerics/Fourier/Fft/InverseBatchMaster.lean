module

public import Library.Numerics.Fourier.Fft.InverseBatch

@[expose] public section

/-!
The master theorem of the batched inverse transform.  The export `ifftBatch` takes the length `n`
of each transform and an array `xs` of `b` signals of `n` complex values in the layout of
`fftBatch`, and applies the tests of `fftBatch` before any allocation.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open Library.Numerics.Reductions.Binary64 (finite_get)

set_option exponentiation.threshold 4096

theorem ifftBatch_export :
    ({ name := "ifftBatch", funcIdx := 28 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- For an array of fewer than `2 ^ 62` floats, every input other than `n = 2 ^ m` with
`2 · 2 ^ m · b` floats, `b > 0`, whose signals pass `massOk` gives the empty array, which is all
that the call then allocates (`ifftBatch_bound_reject`). -/
theorem ifftBatchWith_reject (inv half : Array UInt64) (n : UInt64) (xs : Array Float)
    (hs : xs.size < 2 ^ 62)
    (h : ¬ ∃ m b : ℕ, n.toNat = 2 ^ m ∧ xs.size = 2 * 2 ^ m * b ∧ 0 < b ∧
      ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true) :
    ifftBatchWith inv half n xs = #[] := by
  unfold ifftBatchWith
  simp only []
  split
  · rename_i hc
    exact absurd (batch_cond n xs hs hc) h
  · rfl

/-- A nonempty result of `ifftBatchWith` comes from `n = 2 ^ m` and `2 · 2 ^ m · b` floats,
`b > 0`, whose signals pass `massOk`. -/
theorem ifftBatchWith_nonempty (inv half : Array UInt64) (n : UInt64) (xs : Array Float)
    (hs : xs.size < 2 ^ 62) (hne : ifftBatchWith inv half n xs ≠ #[]) :
    ∃ m b : ℕ, n.toNat = 2 ^ m ∧ xs.size = 2 * 2 ^ m * b ∧ 0 < b ∧
      ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true := by
  by_contra h
  exact hne (ifftBatchWith_reject inv half n xs hs h)

/-- The allocation bound of `ifftBatch` for `n = 2 ^ m` and `2 · 2 ^ m · b` floats whose signals
pass: the table, the result, and two buffers of `2 · 2 ^ m` floats,
`40 · 2 ^ m + 8 · 2 · 2 ^ m · b + 224` bytes for `m ≥ 1`, as for `fftBatch`. -/
theorem ifftBatch_bound (xs : Array Float) (m b : ℕ) (hm : m < 30)
    (hsz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62) (hb : 0 < b)
    (hok : ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true) :
    compiled.ifftBatch.bound (UInt64.ofNat (2 ^ m), xs) =
      8 * (2 ^ m / 2 * 2) + 8 * xs.size + 32 * 2 ^ m + 224 := by
  have hp : 2 ^ m < 2 ^ 30 := Nat.pow_lt_pow_right (by norm_num) hm
  have hN := two_pow_toNat m (by omega)
  have hcnt : (xs.size.toUInt64 / (2 * UInt64.ofNat (2 ^ m))).toNat = b := by
    rw [UInt64.toNat_div, size_toUInt64 xs (by omega), hN, hsz,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [compiled.ifftBatch.bound_eq, compiled.ifftBatchWith.bound_eq,
    batch_accepts xs m b hm hsz hs hb, Bool.true_and,
    ite_eq_left ((batch_ok xs m b (by omega) (by rw [← hsz]; omega) _ hcnt).mpr hok),
    Verified.blockCost_eq, Verified.blockCost_eq, Verified.blockCost_eq, UInt64.toNat_div,
    toNat_ofNat_lt (by omega), size_toUInt64 xs (by omega), hN]
  simp only [UInt64.reduceToNat]
  omega

/-- The allocation bound of `ifftBatch` for every other input, the empty array included: one empty
array. -/
theorem ifftBatch_bound_reject (n : UInt64) (xs : Array Float) (hs : xs.size < 2 ^ 62)
    (h : ¬ ∃ m b : ℕ, n.toNat = 2 ^ m ∧ xs.size = 2 * 2 ^ m * b ∧ 0 < b ∧
      ∀ c < b, massOk xs (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true) :
    compiled.ifftBatch.bound (n, xs) = 56 := by
  rw [compiled.ifftBatch.bound_eq, compiled.ifftBatchWith.bound_eq]
  split
  · rename_i hc
    exact absurd (batch_cond n xs hs hc) h
  · rfl

/-- The export `ifftBatch`, called on any length `n` and array `xs` of floats from a store with
room for `compiled.ifftBatch.bound (n, xs)` bytes, which `ifftBatch_bound` and
`ifftBatch_bound_reject` state, returns without a trap.  A nonempty result comes from `n = 2 ^ m`
and `2 · 2 ^ m · b` finite floats, `b > 0`, holds as many floats, and for each signal `c < b` with
values `x_j = u_j + i v_j`, `u_j` at float `2 · 2 ^ m · c + 2 j` and `v_j` at the next, the mass
`M_c = Σ_j (|u_j| + |v_j|)` is at most `2 ^ 1000` and the floats `2 · 2 ^ m · c + 2 k` and the next
are finite and lie within `(m (5 / 2 ^ 49) + 2 ^ -52) M_c / 2 ^ m + 2 ^ -1071` of the real and
imaginary parts of the inverse transform `(1 / 2 ^ m) Σ_j x_j e ^ (2 π i j k / 2 ^ m)` of that
signal.  Every other input, the empty array included, gives the empty array, and `n = 2 ^ m` with
`2 · 2 ^ m · b` finite floats, `b > 0`, and `M_c ≤ 2 ^ 1000 - 2 ^ 981` for every signal gives a
nonempty result. -/
theorem ifftBatch_master :
    Verified.Master compiled.module compiled.tables "ifftBatch" compiled.ifftBatch.bound
      (fun _ : UInt64 × Array Float => True)
      (fun x (y : Array Float) =>
        (y ≠ #[] → ∃ m b : ℕ, x.1.toNat = 2 ^ m ∧ x.2.size = 2 * 2 ^ m * b ∧ 0 < b ∧
          (∀ v ∈ x.2, Finite v.toBits) ∧ y.size = x.2.size ∧ ∀ c < b,
            ∑ j ∈ range (2 ^ m), (|value x.2[2 * 2 ^ m * c + 2 * j]!.toBits| +
              |value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits|) ≤ 2 ^ 1000 ∧
            ∀ k < 2 ^ m,
              Finite y[2 * 2 ^ m * c + 2 * k]!.toBits ∧
              Finite y[2 * 2 ^ m * c + 2 * k + 1]!.toBits ∧
              |value y[2 * 2 ^ m * c + 2 * k]!.toBits - (∑ j ∈ range (2 ^ m),
                  (value x.2[2 * 2 ^ m * c + 2 * j]!.toBits *
                      Real.cos (2 * Real.pi * j * k / 2 ^ m) -
                    value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits *
                      Real.sin (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m| ≤
                (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (∑ j ∈ range (2 ^ m),
                  (|value x.2[2 * 2 ^ m * c + 2 * j]!.toBits| +
                    |value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits|)) / 2 ^ m + 1 / 2 ^ 1071 ∧
              |value y[2 * 2 ^ m * c + 2 * k + 1]!.toBits - (∑ j ∈ range (2 ^ m),
                  (value x.2[2 * 2 ^ m * c + 2 * j]!.toBits *
                      Real.sin (2 * Real.pi * j * k / 2 ^ m) +
                    value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits *
                      Real.cos (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m| ≤
                (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (∑ j ∈ range (2 ^ m),
                  (|value x.2[2 * 2 ^ m * c + 2 * j]!.toBits| +
                    |value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits|)) / 2 ^ m + 1 / 2 ^ 1071) ∧
        ∀ m b : ℕ, x.1.toNat = 2 ^ m → x.2.size = 2 * 2 ^ m * b → 0 < b →
          (∀ v ∈ x.2, Finite v.toBits) →
          (∀ c < b, ∑ j ∈ range (2 ^ m), (|value x.2[2 * 2 ^ m * c + 2 * j]!.toBits| +
            |value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits|) ≤ 2 ^ 1000 - 2 ^ 981) →
          y ≠ #[]) :=
  .of_trapFree compiled.ifftBatch.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    ifftBatch_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, _, ⟨_, _, hxs⟩⟩ _ => by
      have hs := size_lt hxs.values.size_lt_memory32
      have hdom : ∀ m b : ℕ, x.1.toNat = 2 ^ m → x.2.size = 2 * 2 ^ m * b → 0 < b →
          m ≤ 27 ∧ ifftBatch x.1 x.2 = ifftBatch (UInt64.ofNat (2 ^ m)) x.2 := by
        intro m b hn hsz hb
        have hm : m ≤ 27 := by
          by_contra hm
          have : 2 ^ 28 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 2 * 2 ^ m ≤ 2 * 2 ^ m * b := Nat.le_mul_of_pos_right _ hb
          omega
        have hn' : x.1 = UInt64.ofNat (2 ^ m) := by
          apply UInt64.toNat.inj
          have : 2 ^ m < 2 ^ 64 := by rw [← hn]; exact x.1.toNat_lt
          rw [hn, toNat_ofNat_lt this]
        exact ⟨hm, by rw [hn']⟩
      refine ⟨fun hne => ?_, fun m b hn hsz hb hf hM => ?_⟩
      · obtain ⟨m, b, hn, hsz, hb, hok⟩ := ifftBatchWith_nonempty _ _ x.1 x.2 (by omega) hne
        obtain ⟨hm, hfb⟩ := hdom m b hn hsz hb
        have hN0 : 0 < 2 * 2 ^ m := by positivity
        have hget := ifftBatch_get x.2 m b (by omega) hsz (by omega) hb hok
        have hsig : ∀ c < b, (∀ j < 2 * 2 ^ m, Finite x.2[2 * 2 ^ m * c + j]!.toBits) ∧
            ∑ j ∈ range (2 ^ m), (|value x.2[2 * 2 ^ m * c + 2 * j]!.toBits| +
              |value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits|) ≤ 2 ^ 1000 := by
          intro c hc
          have : 2 * 2 ^ m * c + 2 * 2 ^ m ≤ 2 * 2 ^ m * b := by nlinarith
          obtain ⟨h1, h2⟩ := massOk_sound x.2 (2 * 2 ^ m * c) (2 * 2 ^ m) (by omega) (by omega)
            (hok c hc)
          rw [mass_pairs] at h2
          exact ⟨h1, h2⟩
        have hall : ∀ v ∈ x.2, Finite v.toBits := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
          rw [← getElem!_pos x.2 i hi]
          have hc : i / (2 * 2 ^ m) < b := by
            rw [Nat.div_lt_iff_lt_mul hN0, mul_comm]
            rw [hsz] at hi
            exact hi
          have := (hsig _ hc).1 (i % (2 * 2 ^ m)) (Nat.mod_lt _ hN0)
          rwa [Nat.div_add_mod] at this
        refine ⟨m, b, hn, hsz, hb, hall, by rw [hfb]; exact hget.1,
          fun c hc => ⟨(hsig c hc).2, fun k hk => ?_⟩⟩
        have hlt : 2 * 2 ^ m * c + 2 * 2 ^ m ≤ 2 * 2 ^ m * b := by nlinarith
        set blk := blockOf x.2 (2 ^ m) c with hblk
        have hbs : blk.size = 2 * 2 ^ m := blockOf_size _ _ _
        have hbf : ∀ v ∈ blk, Finite v.toBits := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
          rw [hbs] at hi
          rw [← getElem!_pos blk i (by rw [hbs]; exact hi), hblk, blockOf_get _ _ _ _ hi]
          exact (hsig c hc).1 i hi
        have hval : ∀ j < 2 ^ m, blk[2 * j]! = x.2[2 * 2 ^ m * c + 2 * j]! ∧
            blk[2 * j + 1]! = x.2[2 * 2 ^ m * c + 2 * j + 1]! := fun j hj =>
          ⟨blockOf_get _ _ _ _ (by omega), blockOf_get _ _ _ _ (by omega)⟩
        have hbM : ∑ j ∈ range (2 ^ m),
            (|value blk[2 * j]!.toBits| + |value blk[2 * j + 1]!.toBits|) =
            ∑ j ∈ range (2 ^ m), (|value x.2[2 * 2 ^ m * c + 2 * j]!.toBits| +
              |value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits|) :=
          sum_congr rfl fun j hj => by
            rw [(hval j (mem_range.mp hj)).1, (hval j (mem_range.mp hj)).2]
        have hbok : massOk blk 0 blk.size.toUInt64 = true := by
          rw [hblk, ← massOk_block x.2 (2 ^ m) c (by omega)]
          exact hok c hc
        obtain ⟨_, he⟩ := ifft_core_error blk m hbs (by omega) hbf hbok
          (by rw [hbM]; exact (hsig c hc).2)
        obtain ⟨hre, him⟩ := he k hk
        rw [hbM] at hre him
        have e1 : ∑ j ∈ range (2 ^ m), (value blk[2 * j]!.toBits *
              Real.cos (2 * Real.pi * j * k / 2 ^ m) -
            value blk[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) =
            ∑ j ∈ range (2 ^ m), (value x.2[2 * 2 ^ m * c + 2 * j]!.toBits *
              Real.cos (2 * Real.pi * j * k / 2 ^ m) -
            value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits *
              Real.sin (2 * Real.pi * j * k / 2 ^ m)) :=
          sum_congr rfl fun j hj => by
            rw [(hval j (mem_range.mp hj)).1, (hval j (mem_range.mp hj)).2]
        have e2 : ∑ j ∈ range (2 ^ m), (value blk[2 * j]!.toBits *
              Real.sin (2 * Real.pi * j * k / 2 ^ m) +
            value blk[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m)) =
            ∑ j ∈ range (2 ^ m), (value x.2[2 * 2 ^ m * c + 2 * j]!.toBits *
              Real.sin (2 * Real.pi * j * k / 2 ^ m) +
            value x.2[2 * 2 ^ m * c + 2 * j + 1]!.toBits *
              Real.cos (2 * Real.pi * j * k / 2 ^ m)) :=
          sum_congr rfl fun j hj => by
            rw [(hval j (mem_range.mp hj)).1, (hval j (mem_range.mp hj)).2]
        rw [e1] at hre
        rw [e2] at him
        have y0 : (ifftBatch x.1 x.2)[2 * 2 ^ m * c + 2 * k]! = (ifft blk)[2 * k]! := by
          rw [hfb]
          exact ifftBatch_eq x.2 m b (by omega) hsz (by omega) hok c hc (2 * k) (by omega)
        have y1 : (ifftBatch x.1 x.2)[2 * 2 ^ m * c + 2 * k + 1]! = (ifft blk)[2 * k + 1]! := by
          rw [hfb]
          exact ifftBatch_eq x.2 m b (by omega) hsz (by omega) hok c hc (2 * k + 1) (by omega)
        show Finite (ifftBatch x.1 x.2)[2 * 2 ^ m * c + 2 * k]!.toBits ∧ _
        rw [y0, y1]
        exact ⟨hre.1, him.1, hre.2, him.2⟩
      · obtain ⟨hm, hfb⟩ := hdom m b hn hsz hb
        have hok : ∀ c < b,
            massOk x.2 (UInt64.ofNat (2 * 2 ^ m * c)) (UInt64.ofNat (2 * 2 ^ m)) = true := by
          intro c hc
          have : 2 * 2 ^ m * c + 2 * 2 ^ m ≤ 2 * 2 ^ m * b := by nlinarith
          exact massOk_complete x.2 _ _ (by omega) (by omega) (fun i _ => finite_get x.2 hf _)
            (by rw [mass_pairs]; exact hM c hc)
        have hget := ifftBatch_get x.2 m b (by omega) hsz (by omega) hb hok
        intro h0
        have h1 := hget.1
        rw [← hfb] at h1
        change (ifftBatch x.1 x.2).size = x.2.size at h1
        rw [show ifftBatch x.1 x.2 = #[] from h0] at h1
        have : 0 < 2 * 2 ^ m * b := by positivity
        simp at h1
        omega

#print axioms ifftBatch_master
#print axioms ifftBatch_bound
#print axioms ifftBatch_bound_reject

end Library.Numerics.Fourier.Fft
