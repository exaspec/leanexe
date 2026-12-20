module

public import Library.Numerics.Fourier.Fno.AcceptJets
public import Library.Numerics.Integration.Fourier.Accept

@[expose] public section

/-!
Acceptance of the spectral sum with a bound of its real jet.  For `2^-20 ≤ L ≤ 2^20`, at most
1024 modes, a cell `[a, b]` of `[0, L]`, multipliers at most `B`, and coefficient intervals at most
`Z` in magnitude, every interval of `omega` is at most `Ω = 31 (K + 1) / L + 1` (`omega_bounded`),
each mode adds terms at most `T = 300 (Ω + 1)^2 (B Z + 1)` to the real jet (`step_terms`), and the
loop over the `2K + 1` modes, which rounds each sum outward, keeps the real jet at most
`(2K + 1)(2T + 1)` (`spectralJet_small`).
-/

set_option exponentiation.threshold 4096

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Polynomial (Bounded Bounded.mono add_bounded sub_bounded mul_bounded
  point_bounded)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)
open Library.Numerics.Integration.Fourier (piI_bounded div_point_bounded cosI_bounded sinI_bounded)
open Library.Numerics.LinearAlgebra.Interval (ofNat_toNat toNat_toUInt64)
open Library.Numerics.Fourier.Layer (jetValid_of_jetOn)

theorem index_bounded (j : ℕ) (hj : j ≤ 2 ^ 53) : Bounded (point (UInt64.ofNat j).toFloat) j := by
  have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  obtain ⟨f, he⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact (UInt64.ofNat j)
    (by rw [hj']; exact hj)
  rw [hj'] at he
  have hv : value (UInt64.ofNat j).toFloat.toBits = j := by
    have h0 : |value (UInt64.ofNat j).toFloat.toBits - j| = 0 :=
      le_antisymm (by simpa using he) (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h0
    exact h0
  have := point_bounded f
  rwa [hv, abs_of_nonneg (Nat.cast_nonneg j)] at this

/-- The interval of `ω` of mode `j - K` is accepted, at most `Ω` in magnitude, and contains `ω`. -/
theorem omega_bounded {L : Float} {j K : ℕ} (hK : K ≤ 1024) (hj : j ≤ 2 * K)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 20 ≤ value L.toBits) :
    Bounded (omega L (UInt64.ofNat j) (UInt64.ofNat K)) (omegaB K (value L.toBits)) ∧
      Contains (omega L (UInt64.ofNat j) (UInt64.ofNat K))
        (2 * Real.pi * (((j : ℤ) - K : ℤ) : ℝ) / value L.toBits) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by norm_num) hl
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have hK' : (K : ℝ) ≤ 1024 := by exact_mod_cast hK
  have hj' : (j : ℝ) ≤ 2 * K := by exact_mod_cast hj
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have b2 := (add_bounded piI_bounded piI_bounded (by rw [hu]; norm_num)).mono (B' := 9)
    (by rw [hu]; norm_num)
  have bs := (sub_bounded (index_bounded j (by omega)) (index_bounded K (by omega))
    (by rw [hu]; nlinarith)).mono (B' := 3 * K + 1) (by rw [hu]; nlinarith)
  have bm := (mul_bounded b2 bs (by rw [hu, hη]; nlinarith)).mono (B' := 28 * (K + 1))
    (by rw [hu, hη]; nlinarith)
  have hq0 : 0 ≤ 28 * (K + 1) / value L.toBits := by positivity
  have hqb : 28 * (K + 1) / value L.toBits ≤ 2 ^ 40 := by
    rw [div_le_iff₀ hp]
    have : (2 : ℝ) ^ 40 * (1 / 2 ^ 20) = 2 ^ 20 := by norm_num
    nlinarith
  have bd := div_point_bounded bm hL hp (by rw [hu, hη]; nlinarith)
  have e : omegaB K (value L.toBits) = 31 / 28 * (28 * (K + 1) / value L.toBits) + 1 := by
    unfold omegaB; ring
  have bd' := bd.mono (B' := omegaB K (value L.toBits)) (by rw [e, hu, hη]; nlinarith)
  unfold omega at bd' ⊢
  exact ⟨bd', encloses_omega L j K (by omega) (by omega) bd'.1⟩

theorem omegaB_nonneg (K : ℕ) {L : ℝ} (hL : 0 < L) : 0 ≤ omegaB K L := by
  unfold omegaB; positivity

theorem omegaB_le (K : ℕ) {L : ℝ} (hK : K ≤ 1024) (hl : 1 / 2 ^ 20 ≤ L) : omegaB K L ≤ 2 ^ 40 := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hK' : (K : ℝ) ≤ 1024 := by exact_mod_cast hK
  unfold omegaB
  have : 31 * ((K : ℝ) + 1) / L ≤ 2 ^ 39 := by
    rw [div_le_iff₀ hp]
    have : (2 : ℝ) ^ 39 * (1 / 2 ^ 20) = 2 ^ 19 := by norm_num
    nlinarith
  linarith

/-- The terms that one mode adds to the real jet, from bounds of the interval of `ω`, of `cos` and
`sin` of the phase, of the multiplier's parts, and of the coefficient's parts. -/
theorem step_terms {w c sn pr pi zr zi : Interval} {Ω B Z : ℝ} (hw : Bounded w Ω)
    (hc : Bounded c 1) (hs : Bounded sn 1) (hpr : Bounded pr B) (hpi : Bounded pi B)
    (hzr : Bounded zr Z) (hzi : Bounded zi Z) (hΩ : 0 ≤ Ω) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hsmall : (Ω + 1) ^ 2 * (B * Z + 1) ≤ 2 ^ 700) :
    Bounded (sub (mul (sub (mul pr zr) (mul pi zi)) c) (mul (add (mul pr zi) (mul pi zr)) sn))
        (specT Ω B Z) ∧
      Bounded (mul w (add (mul (sub (mul pr zr) (mul pi zi)) sn)
        (mul (add (mul pr zi) (mul pi zr)) c))) (specT Ω B Z) ∧
      Bounded (mul (Interval.sq w)
        (sub (mul (sub (mul pr zr) (mul pi zi)) c) (mul (add (mul pr zi) (mul pi zr)) sn)))
        (specT Ω B Z) := by
  have hBZ : B * Z ≤ 2 ^ 700 := by nlinarith [sq_nonneg Ω]
  have hΩ2 : Ω * Ω ≤ 2 ^ 700 := by nlinarith [mul_nonneg hB hZ]
  have hΩ1 : Ω ≤ 2 ^ 700 := by nlinarith
  have m1 := bmul hpr hzr (by linarith)
  have m2 := bmul hpi hzi (by linarith)
  have m3 := bmul hpr hzi (by linarith)
  have m4 := bmul hpi hzr (by linarith)
  have hp := bsub m1 m2 (by linarith)
  have hq := badd m3 m4 (by linarith)
  have pc := bmul hp hc (by linarith)
  have qs := bmul hq hs (by linarith)
  have ps := bmul hp hs (by linarith)
  have qc := bmul hq hc (by linarith)
  have hu := bsub pc qs (by linarith)
  have hv := badd ps qc (by linarith)
  have esq : Interval.sq w = mul (Interval.abs w) (Interval.abs w) := rfl
  have hw2 : Bounded (Interval.sq w) (2 * (Ω * Ω) + 1) := by
    rw [esq]; exact bmul (abs_bounded hw) (abs_bounded hw) (by linarith)
  have hwv := bmul hw hv (by nlinarith [mul_nonneg hB hZ])
  have hwu := bmul hw2 hu (by nlinarith [mul_nonneg hB hZ])
  have hT : 0 ≤ (Ω + 1) ^ 2 * (B * Z + 1) := by positivity
  unfold specT
  refine ⟨hu.mono ?_, hwv.mono ?_, hwu.mono ?_⟩ <;> nlinarith [mul_nonneg hB hZ, sq_nonneg Ω]

/-- The real jet after one mode, for variable arguments, so that its projections reduce without
unfolding them. -/
theorem modeStep_re_eq (inv half : Array UInt64) (L : Float) (X : Interval) (K : UInt64)
    (rre rim zrl zrh zil zih : Array Float) (j : UInt64) (s : SpectralJet) :
    (modeStep inv half L X K rre rim zrl zrh zil zih j s).re =
      ⟨add s.re.val (sub (mul (sub (mul (point rre[j.toNat]!) ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩)
          (mul (point rim[j.toNat]!) ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩))
          (cosI inv half (mul (omega L j K) X)))
        (mul (add (mul (point rre[j.toNat]!) ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩)
          (mul (point rim[j.toNat]!) ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩))
          (sinI inv half (mul (omega L j K) X)))),
        sub s.re.d1 (mul (omega L j K)
          (add (mul (sub (mul (point rre[j.toNat]!) ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩)
            (mul (point rim[j.toNat]!) ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩))
            (sinI inv half (mul (omega L j K) X)))
          (mul (add (mul (point rre[j.toNat]!) ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩)
            (mul (point rim[j.toNat]!) ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩))
            (cosI inv half (mul (omega L j K) X))))),
        sub s.re.d2 (mul (Interval.sq (omega L j K))
          (sub (mul (sub (mul (point rre[j.toNat]!) ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩)
            (mul (point rim[j.toNat]!) ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩))
            (cosI inv half (mul (omega L j K) X)))
          (mul (add (mul (point rre[j.toNat]!) ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩)
            (mul (point rim[j.toNat]!) ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩))
            (sinI inv half (mul (omega L j K) X)))))⟩ := rfl

/-- A sum or difference of an accumulator of magnitude at most `A` and a term at most `T`, rounded
outward, is at most `(A + T)(1 + 2^-50) + 2^-1074`. -/
theorem acc_add {P Q : Interval} {A T : ℝ} (hP : Bounded P A) (hQ : Bounded Q T)
    (h : A + T ≤ 2 ^ 880) :
    Bounded (add P Q) ((A + T) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1074) ∧
      Bounded (sub P Q) ((A + T) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1074) := by
  have hu : u = 1 / 2 ^ 53 := u_eq
  have h0 : 0 ≤ A + T := add_nonneg ((abs_nonneg _).trans hP.2.2.2.1) ((abs_nonneg _).trans hQ.2.2.2.1)
  constructor
  · refine (add_bounded hP hQ (by rw [hu]; nlinarith)).mono ?_
    rw [hu]; nlinarith
  · refine (sub_bounded hP hQ (by rw [hu]; nlinarith)).mono ?_
    rw [hu]; nlinarith

/-- On a cell of `[0, L]`, the phase of mode `j - K` gives intervals of `cos` and `sin` with ends in
`[-1, 1]`. -/
theorem phase_trig {L a b : Float} {j K : ℕ} (hK : K ≤ 1024) (hj : j ≤ 2 * K)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 20 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 20)
    (fa : Finite a.toBits) (fb : Finite b.toBits) (ha : 0 ≤ value a.toBits)
    (hab : value a.toBits ≤ value b.toBits) (hbL : value b.toBits ≤ value L.toBits) :
    Bounded (cosI Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (mul (omega L (UInt64.ofNat j) (UInt64.ofNat K)) ⟨0, a, b⟩)) 1 ∧
      Bounded (sinI Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (mul (omega L (UInt64.ofNat j) (UInt64.ofNat K)) ⟨0, a, b⟩)) 1 := by
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  obtain ⟨hw, cw⟩ := omega_bounded (L := L) (j := j) hK hj hL hl
  have hΩ := omegaB_le K hK hl
  have hΩ0 := omegaB_nonneg K (lt_of_lt_of_le (by norm_num) hl)
  have hX : Bounded ⟨0, a, b⟩ (value L.toBits) :=
    ⟨rfl, fa, fb, by rw [abs_of_nonneg ha]; linarith, by rw [abs_of_nonneg (ha.trans hab)]; exact hbL⟩
  have hL0 : 0 ≤ value L.toBits := ha.trans (hab.trans hbL)
  have hm : omegaB K (value L.toBits) * value L.toBits ≤ 2 ^ 60 := by
    have := mul_le_mul hΩ hh hL0 (by norm_num)
    linarith [show (2 : ℝ) ^ 40 * 2 ^ 20 = 2 ^ 60 by norm_num]
  have ht := mul_bounded hw hX (by rw [hu, hη]; nlinarith)
  have hT : ((1 + u) * (omegaB K (value L.toBits) * value L.toBits) + η) * (1 + 1 / 2 ^ 52) +
      1 / 2 ^ 1074 ≤ 2 ^ 800 := by rw [hu, hη]; nlinarith
  have hct : Contains (mul (omega L (UInt64.ofNat j) (UInt64.ofNat K)) ⟨0, a, b⟩)
      (2 * Real.pi * (((j : ℤ) - K : ℤ) : ℝ) / value L.toBits * value a.toBits) :=
    encloses_mul (fun _ => cw) (fun _ => ⟨rfl, fa, fb, le_rfl, hab⟩) ht.1
  exact ⟨cosI_bounded ht hT hct, sinI_bounded ht hT hct⟩

/-- The real jet of the loop over the modes stays at most `(2K + 1)(2T + 1)`. -/
theorem modeLoop_re_bounded {L a b : Float} {rre rim zrl zrh zil zih : Array Float} {K : ℕ}
    (hK : K ≤ 1024) (hsz : rre.size = 2 * K + 1) (hL : Finite L.toBits)
    (hl : 1 / 2 ^ 20 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 20)
    (fa : Finite a.toBits) (fb : Finite b.toBits) (ha : 0 ≤ value a.toBits)
    (hab : value a.toBits ≤ value b.toBits) (hbL : value b.toBits ≤ value L.toBits)
    {B Z : ℝ} (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hR : ∀ j < 2 * K + 1, Finite rre[j]!.toBits ∧ Finite rim[j]!.toBits ∧
      |value rre[j]!.toBits| ≤ B ∧ |value rim[j]!.toBits| ≤ B)
    (hz : ∀ j < 2 * K + 1, Finite zrl[j]!.toBits ∧ Finite zrh[j]!.toBits ∧
      |value zrl[j]!.toBits| ≤ Z ∧ |value zrh[j]!.toBits| ≤ Z ∧ Finite zil[j]!.toBits ∧
      Finite zih[j]!.toBits ∧ |value zil[j]!.toBits| ≤ Z ∧ |value zih[j]!.toBits| ≤ Z)
    (hsmall : (omegaB K (value L.toBits) + 1) ^ 2 * (B * Z + 1) ≤ 2 ^ 700) :
    let s := modeLoop Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L a b
      rre rim zrl zrh zil zih
    let T := specT (omegaB K (value L.toBits)) B Z
    Bounded s.re.val ((2 * K + 1) * (2 * T + 1)) ∧ Bounded s.re.d1 ((2 * K + 1) * (2 * T + 1)) ∧
      Bounded s.re.d2 ((2 * K + 1) * (2 * T + 1)) := by
  intro s T
  have hΩ0 := omegaB_nonneg K (lt_of_lt_of_le (by norm_num) hl)
  have hT0 : 0 ≤ T := by unfold T specT; positivity
  have hT1 : T ≤ 2 ^ 710 := by
    unfold T specT
    have : (0 : ℝ) ≤ (omegaB K (value L.toBits) + 1) ^ 2 * (B * Z + 1) := by positivity
    nlinarith
  have hKr : (K : ℝ) ≤ 1024 := by exact_mod_cast hK
  have hKw : rre.size.toUInt64 / 2 = UInt64.ofNat K := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, toNat_toUInt64 (by omega), hsz, ofNat_toNat (by omega)]
    show (2 * K + 1) / 2 = K
    omega
  have zero_b : Bounded (⟨0, 0.0, 0.0⟩ : Interval) 0 :=
    ⟨rfl, zero_lit_value.1, zero_lit_value.1, by rw [zero_lit_value.2, abs_zero],
      by rw [zero_lit_value.2, abs_zero]⟩
  have key := LeanExe.Dialect.loop_induction (n := rre.size.toUInt64) (init := zeroSpectral)
    (f := fun j s => modeStep Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi L ⟨0, a, b⟩ (rre.size.toUInt64 / 2) rre rim zrl zrh zil
      zih j s)
    (fun k s => Bounded s.re.val (2 * (k : ℝ) * T + k) ∧ Bounded s.re.d1 (2 * (k : ℝ) * T + k) ∧
      Bounded s.re.d2 (2 * (k : ℝ) * T + k))
    (by simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]; exact ⟨zero_b, zero_b, zero_b⟩)
    (fun k s hk ih => by
      rw [toNat_toUInt64 (by omega), hsz] at hk
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
      have hkr : (k : ℝ) ≤ 2 * K := by exact_mod_cast (show k ≤ 2 * K by omega)
      rw [modeStep_re_eq, hKw, hk']
      obtain ⟨fr, fi, br, bi⟩ := hR k hk
      obtain ⟨f1, f2, b1, b2, f3, f4, b3, b4⟩ := hz k hk
      have hpr : Bounded (point rre[k]!) B := (point_bounded fr).mono br
      have hpi : Bounded (point rim[k]!) B := (point_bounded fi).mono bi
      have hzr : Bounded (⟨0, zrl[k]!, zrh[k]!⟩ : Interval) Z := ⟨rfl, f1, f2, b1, b2⟩
      have hzi : Bounded (⟨0, zil[k]!, zih[k]!⟩ : Interval) Z := ⟨rfl, f3, f4, b3, b4⟩
      obtain ⟨hc, hs⟩ := phase_trig (j := k) hK (by omega) hL hl hh fa fb ha hab hbL
      obtain ⟨hw, -⟩ := omega_bounded (L := L) (j := k) hK (by omega) hL hl
      obtain ⟨tu, twv, twu⟩ := step_terms hw hc hs hpr hpi hzr hzi hΩ0 hB hZ hsmall
      have hA : 2 * (k : ℝ) * T + k + T ≤ 2 ^ 880 := by nlinarith
      obtain ⟨a0, -⟩ := acc_add ih.1 tu hA
      obtain ⟨-, a1⟩ := acc_add ih.2.1 twv hA
      obtain ⟨-, a2⟩ := acc_add ih.2.2 twu hA
      have q : (2 * (k : ℝ) * T + k + T) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1074 ≤
          2 * ((k + 1 : ℕ) : ℝ) * T + ((k + 1 : ℕ) : ℝ) :=
        accum_le (acc := 2 * (k : ℝ) * T + k) (j := k) hT0 (by omega) le_rfl le_rfl
      exact ⟨a0.mono q, a1.mono q, a2.mono q⟩)
  have hn : ((rre.size.toUInt64.toNat : ℕ) : ℝ) = 2 * K + 1 := by
    rw [toNat_toUInt64 (by omega), hsz]; push_cast; ring
  have hfin : 2 * ((rre.size.toUInt64.toNat : ℕ) : ℝ) * T + ((rre.size.toUInt64.toNat : ℕ) : ℝ) ≤
      (2 * K + 1) * (2 * T + 1) := by
    rw [hn]; nlinarith
  exact ⟨key.1.mono hfin, key.2.1.mono hfin, key.2.2.mono hfin⟩

/-- **Acceptance of the spectral sum.**  On a cell of `[0, L]` with `2^-20 ≤ L ≤ 2^20`, at most
1024 modes, finite multipliers at most `B`, and finite coefficient intervals in order at most `Z` in
magnitude, the real jet of `spectralJet` is accepted, valid, and at most `(2K + 1)(2T + 1)` in
magnitude. -/
theorem spectralJet_small {L a b : Float} {rre rim zrl zrh zil zih : Array Float} {K : ℕ}
    (hK : K ≤ 1024) (hsz : rre.size = 2 * K + 1) (hsz2 : rim.size = 2 * K + 1)
    (hsz3 : zrl.size = 2 * K + 1) (hsz4 : zrh.size = 2 * K + 1) (hsz5 : zil.size = 2 * K + 1)
    (hsz6 : zih.size = 2 * K + 1) (hL : Finite L.toBits) (hl : 1 / 2 ^ 20 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 20) (fa : Finite a.toBits) (fb : Finite b.toBits)
    (ha : 0 ≤ value a.toBits) (hab : value a.toBits ≤ value b.toBits)
    (hbL : value b.toBits ≤ value L.toBits) {B Z : ℝ} (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hR : ∀ j < 2 * K + 1, Finite rre[j]!.toBits ∧ Finite rim[j]!.toBits ∧
      |value rre[j]!.toBits| ≤ B ∧ |value rim[j]!.toBits| ≤ B)
    (hz : ∀ j < 2 * K + 1, Finite zrl[j]!.toBits ∧ Finite zrh[j]!.toBits ∧
      |value zrl[j]!.toBits| ≤ Z ∧ |value zrh[j]!.toBits| ≤ Z ∧ Finite zil[j]!.toBits ∧
      Finite zih[j]!.toBits ∧ |value zil[j]!.toBits| ≤ Z ∧ |value zih[j]!.toBits| ≤ Z)
    (hzo : ∀ j < 2 * K + 1, value zrl[j]!.toBits ≤ value zrh[j]!.toBits ∧
      value zil[j]!.toBits ≤ value zih[j]!.toBits)
    (hsmall : (omegaB K (value L.toBits) + 1) ^ 2 * (B * Z + 1) ≤ 2 ^ 700) :
    Small (spectralJet L a b rre rim zrl zrh zil zih).re
      ((2 * K + 1) * (2 * specT (omegaB K (value L.toBits)) B Z + 1)) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by norm_num) hl
  have hvalid : ValidSpectral L a b rre rim zrl zrh zil zih := by
    refine ⟨hL, hp, fa, fb, hab, by omega, by omega, by omega, by omega, by omega, by omega,
      fun j hj => ?_⟩
    rw [hsz] at hj
    obtain ⟨f1, f2, -, -⟩ := hR j hj
    obtain ⟨g1, g2, -, -, g3, g4, -, -⟩ := hz j hj
    obtain ⟨o1, o2⟩ := hzo j hj
    exact ⟨f1, f2, g1, g2, o1, g3, g4, o2⟩
  have heq : spectralJet L a b rre rim zrl zrh zil zih =
      modeLoop Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L a b rre
        rim zrl zrh zil zih := by
    rw [spectralJet_eq, ite_eq_left ((validSpectral_iff (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).mpr hvalid)]
  obtain ⟨b0, b1, b2⟩ := modeLoop_re_bounded (rre := rre) (rim := rim) (zrl := zrl) (zrh := zrh)
    (zil := zil) (zih := zih) hK hsz hL hl hh fa fb ha hab hbL hB hZ hR hz hsmall
  have hacc : Accepted (spectralJet L a b rre rim zrl zrh zil zih).re := by
    rw [heq]; exact ⟨b0.1, b1.1, b2.1⟩
  -- a coefficient vector in the boxes gives the enclosure, hence the order of the ends
  set ζ : ℤ → ℂ := fun k => ⟨value zrl[(k + K).toNat]!.toBits, value zil[(k + K).toNat]!.toBits⟩
  have hζ : CoeffIn zrl zrh zil zih (rre.size / 2) ζ := by
    rw [hsz, show (2 * K + 1) / 2 = K by omega]
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨o1, o2⟩ := hzo (k + K).toNat (by omega)
    exact ⟨le_rfl, o1, le_rfl, o2⟩
  have spec := (spectralJet_spec L a b rre rim zrl zrh zil zih (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).2.2.2 ζ hζ
  have hv := jetValid_of_jetOn hab (spec.2.1 hacc)
  rw [heq] at hv ⊢
  exact small_of hv (mag_le_of_bounded b0) (mag_le_of_bounded b1) (mag_le_of_bounded b2)

end Library.Numerics.Fourier.Fno
