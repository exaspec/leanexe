module

public import Library.Numerics.Fourier.Spectral.RealProof
public import Library.Numerics.Interval.FunctionsProof
public import Library.Numerics.LinearAlgebra.Interval.Proof
public import Library.Numerics.Reductions.Binary64

@[expose] public section

/-!
The program's theorems.  `validSpectral_iff` proves the input check equivalent to `ValidSpectral`.
`modeLoop_encloses`, proved by induction over the loop, states that for valid input, after the
modes `j < J`, each interval of the state encloses the partial sum over those modes of the real or
the imaginary part of the terms with `m = 0, 1, 2`, at every real point of the cell and for every
`ζ` in the coefficient intervals.
One mode's step composes the interval library's `encloses_*` theorems with `encloses_pi`,
`encloses_cosI`, and `encloses_sinI` and the identities of `mode_parts`.  `spectralJet_spec` gives
the relation `SpectralJetSpec`, and `spectralJet_sound` states the enclosures for the coefficients
`zhat` of a function on `[0, L]`.
-/

namespace Library.Numerics.Fourier.Spectral

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat size_eq_of_toUInt64)
open LeanExe.ProofKit.F64Approx

/-! ### The input check -/

theorem odd_iff {s : ℕ} (h : s < 2 ^ 64) : (s.toUInt64 % 2 == 1) = true ↔ s % 2 = 1 := by
  rw [beq_iff_eq]
  constructor
  · intro e
    have := congrArg UInt64.toNat e
    rwa [UInt64.toNat_mod, toNat_toUInt64 h] at this
  · intro e
    apply UInt64.toNat.inj
    rw [UInt64.toNat_mod, toNat_toUInt64 h]
    exact e

theorem size_beq {s t : ℕ} (hs : s < 2 ^ 64) (ht : t < 2 ^ 64) :
    (s.toUInt64 == t.toUInt64) = true ↔ s = t :=
  ⟨size_eq_of_toUInt64 hs ht, fun e => by rw [e]; exact beq_self_eq_true _⟩

theorem zero_lt_iff {L : Float} (hL : Finite L.toBits) : (0.0 : Float) < L ↔ 0 < value L.toBits := by
  rw [lt_iff_value zero_lit_value.1 hL, zero_lit_value.2]

/-- The check of one index of the arrays. -/
theorem entry_iff (rre rim zrl zrh zil zih : Array Float) (j : ℕ) :
    (finite rre[j]! && finite rim[j]! && finite zrl[j]! && finite zrh[j]! && zrl[j]! ≤ zrh[j]! &&
        finite zil[j]! && finite zih[j]! && zil[j]! ≤ zih[j]!) = true ↔
      Finite rre[j]!.toBits ∧ Finite rim[j]!.toBits ∧ Finite zrl[j]!.toBits ∧
        Finite zrh[j]!.toBits ∧ value zrl[j]!.toBits ≤ value zrh[j]!.toBits ∧
        Finite zil[j]!.toBits ∧ Finite zih[j]!.toBits ∧
        value zil[j]!.toBits ≤ value zih[j]!.toBits := by
  simp only [Bool.and_eq_true, finite_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, l1⟩, f5⟩, f6⟩, l2⟩
    exact ⟨f1, f2, f3, f4, (le_iff_value f3 f4).mp (of_decide_eq_true l1), f5, f6,
      (le_iff_value f5 f6).mp (of_decide_eq_true l2)⟩
  · rintro ⟨f1, f2, f3, f4, l1, f5, f6, l2⟩
    exact ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, decide_eq_true ((le_iff_value f3 f4).mpr l1)⟩, f5⟩, f6⟩,
      decide_eq_true ((le_iff_value f5 f6).mpr l2)⟩

theorem validSpectral_iff {L a b : Float} {rre rim zrl zrh zil zih : Array Float}
    (h1 : rre.size < 2 ^ 64) (h2 : rim.size < 2 ^ 64) (h3 : zrl.size < 2 ^ 64)
    (h4 : zrh.size < 2 ^ 64) (h5 : zil.size < 2 ^ 64) (h6 : zih.size < 2 ^ 64) :
    validSpectral L a b rre rim zrl zrh zil zih = true ↔
      ValidSpectral L a b rre rim zrl zrh zil zih := by
  unfold validSpectral ValidSpectral
  simp only
  by_cases hc : (finite L && decide (0.0 < L) && finite a && finite b && decide (a ≤ b) &&
      rre.size.toUInt64 % 2 == 1 && rim.size.toUInt64 == rre.size.toUInt64 &&
      zrl.size.toUInt64 == rre.size.toUInt64 && zrh.size.toUInt64 == rre.size.toUInt64 &&
      zil.size.toUInt64 == rre.size.toUInt64 && zih.size.toUInt64 == rre.size.toUInt64) = true
  · rw [ite_eq_left hc, LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h1]
    simp only [Bool.and_eq_true, finite_iff, odd_iff h1, size_beq h2 h1,
      size_beq h3 h1, size_beq h4 h1, size_beq h5 h1, size_beq h6 h1] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fL, pL⟩, fa⟩, fb⟩, hab⟩, hodd⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := hc
    replace pL := of_decide_eq_true pL
    replace hab := of_decide_eq_true hab
    have hent : ∀ k < rre.size, (finite rre[(UInt64.ofNat k).toNat]! &&
        finite rim[(UInt64.ofNat k).toNat]! && finite zrl[(UInt64.ofNat k).toNat]! &&
        finite zrh[(UInt64.ofNat k).toNat]! &&
        zrl[(UInt64.ofNat k).toNat]! ≤ zrh[(UInt64.ofNat k).toNat]! &&
        finite zil[(UInt64.ofNat k).toNat]! && finite zih[(UInt64.ofNat k).toNat]! &&
        zil[(UInt64.ofNat k).toNat]! ≤ zih[(UInt64.ofNat k).toNat]!) = true ↔
        Finite rre[k]!.toBits ∧ Finite rim[k]!.toBits ∧ Finite zrl[k]!.toBits ∧
        Finite zrh[k]!.toBits ∧ value zrl[k]!.toBits ≤ value zrh[k]!.toBits ∧
        Finite zil[k]!.toBits ∧ Finite zih[k]!.toBits ∧
        value zil[k]!.toBits ≤ value zih[k]!.toBits := fun k hk => by
      rw [ofNat_toNat (hk.trans h1)]
      exact entry_iff rre rim zrl zrh zil zih k
    constructor
    · intro h
      exact ⟨fL, (zero_lt_iff fL).mp pL, fa, fb, (le_iff_value fa fb).mp hab, hodd, e2, e3, e4, e5,
        e6, fun k hk => (hent k hk).mp (h k hk)⟩
    · rintro ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ k hk
      exact (hent k hk).mpr (h k hk)
  · rw [ite_eq_right hc]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨fL, pL, fa, fb, hab, hodd, e2, e3, e4, e5, e6, -⟩
    apply hc
    simp only [Bool.and_eq_true, finite_iff, odd_iff h1, size_beq h2 h1,
      size_beq h3 h1, size_beq h4 h1, size_beq h5 h1, size_beq h6 h1]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fL, decide_eq_true ((zero_lt_iff fL).mpr pL)⟩, fa⟩, fb⟩,
      decide_eq_true ((le_iff_value fa fb).mpr hab)⟩, hodd⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩

/-! ### Statuses -/

theorem sub_status (a b : Interval) : (sub a b).status = 0 ∨ (sub a b).status = 1 := by
  unfold sub join
  split <;> simp

theorem add_status' (a b : Interval) : (add a b).status = 0 ∨ (add a b).status = 1 :=
  Library.Numerics.LinearAlgebra.Interval.add_status a b

/-- Every interval of a state after a step has status 0 or 1. -/
theorem modeStep_status (inv half : Array UInt64) (L : Float) (X : Interval) (K : UInt64)
    (rre rim zrl zrh zil zih : Array Float) (j : UInt64) (s : SpectralJet) :
    ∀ I ∈ parts (modeStep inv half L X K rre rim zrl zrh zil zih j s),
      I.status = 0 ∨ I.status = 1 := by
  simp only [parts, modeStep, List.mem_cons, List.not_mem_nil, or_false]
  rintro I (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact add_status' _ _
  · exact sub_status _ _
  · exact sub_status _ _
  · exact add_status' _ _
  · exact add_status' _ _
  · exact sub_status _ _

/-- The loop of `spectralJetWith`. -/
def modeLoop (inv half : Array UInt64) (L a b : Float) (rre rim zrl zrh zil zih : Array Float) :
    SpectralJet :=
  LeanExe.loop rre.size.toUInt64 zeroSpectral fun j s =>
    modeStep inv half L ⟨0, a, b⟩ (rre.size.toUInt64 / 2) rre rim zrl zrh zil zih j s

theorem spectralJetWith_eq (inv half : Array UInt64) (L a b : Float)
    (rre rim zrl zrh zil zih : Array Float) :
    spectralJetWith inv half L a b rre rim zrl zrh zil zih =
      if validSpectral L a b rre rim zrl zrh zil zih then
        modeLoop inv half L a b rre rim zrl zrh zil zih
      else ⟨invalidJet, invalidJet⟩ := rfl

theorem modeLoop_status (inv half : Array UInt64) (L a b : Float)
    (rre rim zrl zrh zil zih : Array Float) :
    ∀ I ∈ parts (modeLoop inv half L a b rre rim zrl zrh zil zih), I.status = 0 ∨ I.status = 1 :=
  LeanExe.Dialect.loop_induction (n := rre.size.toUInt64) (init := zeroSpectral)
    (f := fun j s => modeStep inv half L ⟨0, a, b⟩ (rre.size.toUInt64 / 2) rre rim zrl zrh zil zih
      j s)
    (fun _ s => ∀ I ∈ parts s, I.status = 0 ∨ I.status = 1)
    (by
      simp only [parts, zeroSpectral, List.mem_cons, List.not_mem_nil, or_false]
      rintro I (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact Or.inl rfl)
    (fun _ s _ _ => modeStep_status _ _ _ _ _ _ _ _ _ _ _ _ s)

/-! ### One mode -/

theorem encloses_point (x : Float) : Encloses (point x) (value x.toBits) := fun h =>
  (point_sound h).2

theorem encloses_of_eq {I : Interval} {x y : ℝ} (h : Encloses I x) (e : x = y) : Encloses I y :=
  e ▸ h

/-- The point interval of `j` as a float contains `j`. -/
theorem encloses_index (j : ℕ) (hj : j ≤ 2 ^ 53) :
    Encloses (point (UInt64.ofNat j).toFloat) (j : ℝ) := by
  have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  obtain ⟨-, he⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact (UInt64.ofNat j)
    (by rw [hj']; exact hj)
  rw [hj'] at he
  refine encloses_of_eq (encloses_point _) ?_
  have := abs_nonneg (value (UInt64.ofNat j).toFloat.toBits - j)
  linarith [abs_le.mp (le_antisymm he this).le]

/-- `omega` contains `2πk/L` for the mode `k = j - K`. -/
theorem encloses_omega (L : Float) (j K : ℕ) (hj : j ≤ 2 ^ 53) (hK : K ≤ 2 ^ 53) :
    Encloses (omega L (UInt64.ofNat j) (UInt64.ofNat K))
      (2 * Real.pi * (((j : ℤ) - K : ℤ) : ℝ) / value L.toBits) := by
  unfold omega
  refine encloses_of_eq (encloses_div (encloses_mul (encloses_add encloses_pi encloses_pi)
    (encloses_sub (encloses_index j hj) (encloses_index K hK))) (encloses_point L)) ?_
  push_cast
  ring

/-- The cell as an interval. -/
theorem encloses_cell {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits) {x : ℝ}
    (hx : x ∈ Set.Icc (value a.toBits) (value b.toBits)) : Encloses ⟨0, a, b⟩ x :=
  fun _ => ⟨rfl, fa, fb, hx.1, hx.2⟩

theorem encloses_box {l h : Float} (fl : Finite l.toBits) (fh : Finite h.toBits) {x : ℝ}
    (h1 : value l.toBits ≤ x) (h2 : x ≤ value h.toBits) : Encloses ⟨0, l, h⟩ x :=
  fun _ => ⟨rfl, fl, fh, h1, h2⟩

/-- The real parts of the terms of the modes `j < J` with the factor of the `m`-th derivative. -/
noncomputable def partRe (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) (J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range J, (mode L R ζ m x ((i : ℤ) - K)).re

/-- The imaginary parts of the terms of the modes `j < J`. -/
noncomputable def partIm (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) (J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range J, (mode L R ζ m x ((i : ℤ) - K)).im

/-- The six intervals of `s` enclose the partial sums over the modes `j < J` at `x`. -/
def StateEncloses (s : SpectralJet) (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (x : ℝ) (J : ℕ) : Prop :=
  Encloses s.re.val (partRe L K R ζ 0 x J) ∧ Encloses s.re.d1 (partRe L K R ζ 1 x J) ∧
    Encloses s.re.d2 (partRe L K R ζ 2 x J) ∧ Encloses s.im.val (partIm L K R ζ 0 x J) ∧
    Encloses s.im.d1 (partIm L K R ζ 1 x J) ∧ Encloses s.im.d2 (partIm L K R ζ 2 x J)

theorem zero_encloses : Encloses (⟨0, 0.0, 0.0⟩ : Interval) 0 := fun _ =>
  ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le, zero_lit_value.2.ge⟩

/-- One step of the loop adds the terms of mode `J`. -/
theorem modeStep_encloses {L a b : Float} {rre rim zrl zrh zil zih : Array Float}
    (hv : ValidSpectral L a b rre rim zrl zrh zil zih) (hs : rre.size ≤ 2 ^ 53) (ζ : ℤ → ℂ)
    (hζ : CoeffIn zrl zrh zil zih (rre.size / 2) ζ) {x : ℝ}
    (hx : x ∈ Set.Icc (value a.toBits) (value b.toBits)) (J : ℕ) (hJ : J < rre.size)
    (s : SpectralJet)
    (h : StateEncloses s (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ x J) :
    StateEncloses (modeStep Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi L ⟨0, a, b⟩ (UInt64.ofNat (rre.size / 2)) rre rim zrl
        zrh zil zih (UInt64.ofNat J) s)
      (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ x (J + 1) := by
  obtain ⟨fL, -, fa, fb, -, hodd, e2, e3, e4, e5, e6, hent⟩ := hv
  obtain ⟨fr, fi, fzl, fzh, -, fwl, fwh, -⟩ := hent J hJ
  set K := rre.size / 2 with hKdef
  set k : ℤ := (J : ℤ) - K with hk
  have hkK : (k + K).toNat = J := by omega
  have hkm : k ∈ Finset.Icc (-(K : ℤ)) K := by rw [Finset.mem_Icc]; omega
  obtain ⟨z1, z2, z3, z4⟩ := hζ k hkm
  rw [hkK] at z1 z2 z3 z4
  have hJn : (UInt64.ofNat J).toNat = J := ofNat_toNat (by omega)
  set ω : ℝ := 2 * Real.pi * k / value L.toBits with hω
  have hw : Encloses (omega L (UInt64.ofNat J) (UInt64.ofNat K)) ω := by
    have := encloses_omega L J K (by omega) (by omega)
    rwa [← hk] at this
  have hX : Encloses (⟨0, a, b⟩ : Interval) x := encloses_cell fa fb hx
  have ht := encloses_mul hw hX
  have hc := encloses_cosI ht
  have hsn := encloses_sinI ht
  have hR : mult rre rim K k = ⟨value rre[J]!.toBits, value rim[J]!.toBits⟩ := by
    rw [mult, hkK]
  have hpr := encloses_point rre[J]!
  have hpi := encloses_point rim[J]!
  have hzr : Encloses (⟨0, zrl[J]!, zrh[J]!⟩ : Interval) (ζ k).re := encloses_box fzl fzh z1 z2
  have hzi : Encloses (⟨0, zil[J]!, zih[J]!⟩ : Interval) (ζ k).im := encloses_box fwl fwh z3 z4
  have hp := encloses_sub (encloses_mul hpr hzr) (encloses_mul hpi hzi)
  have hq := encloses_add (encloses_mul hpr hzi) (encloses_mul hpi hzr)
  have hu := encloses_sub (encloses_mul hp hc) (encloses_mul hq hsn)
  have hv' := encloses_add (encloses_mul hp hsn) (encloses_mul hq hc)
  have hw2 := encloses_sq hw
  obtain ⟨m0r, m0i, m1r, m1i, m2r, m2i⟩ := mode_parts (value L.toBits)
    (mult rre rim K) ζ x k ω _ _ hω rfl rfl
  have hcr : (mult rre rim K k * ζ k).re =
      value rre[J]!.toBits * (ζ k).re - value rim[J]!.toBits * (ζ k).im := by
    rw [hR, Complex.mul_re]
  have hci : (mult rre rim K k * ζ k).im =
      value rre[J]!.toBits * (ζ k).im + value rim[J]!.toBits * (ζ k).re := by
    rw [hR, Complex.mul_im]
  have hU : Encloses _ (mode (value L.toBits) (mult rre rim K) ζ 0 x k).re :=
    encloses_of_eq hu (by rw [m0r, hcr, hci])
  have hV : Encloses _ (mode (value L.toBits) (mult rre rim K) ζ 0 x k).im :=
    encloses_of_eq hv' (by rw [m0i, hcr, hci])
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := h
  have e : modeStep Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L
      ⟨0, a, b⟩ (UInt64.ofNat K) rre rim zrl zrh zil zih (UInt64.ofNat J) s =
      let W := omega L (UInt64.ofNat J) (UInt64.ofNat K)
      let T := mul W ⟨0, a, b⟩
      let C := cosI Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi T
      let Sn := sinI Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi T
      let P := sub (mul (point rre[J]!) ⟨0, zrl[J]!, zrh[J]!⟩)
        (mul (point rim[J]!) ⟨0, zil[J]!, zih[J]!⟩)
      let Q := add (mul (point rre[J]!) ⟨0, zil[J]!, zih[J]!⟩)
        (mul (point rim[J]!) ⟨0, zrl[J]!, zrh[J]!⟩)
      let U := sub (mul P C) (mul Q Sn)
      let V := add (mul P Sn) (mul Q C)
      ⟨⟨add s.re.val U, sub s.re.d1 (mul W V), sub s.re.d2 (mul (sq W) U)⟩,
        ⟨add s.im.val V, add s.im.d1 (mul W U), sub s.im.d2 (mul (sq W) V)⟩⟩ := by
    unfold modeStep
    simp only [hJn]
  rw [e]
  simp only [StateEncloses, partRe, partIm, Finset.sum_range_succ]
  rw [← hk]
  refine ⟨encloses_add s0 hU, ?_, ?_, encloses_add s3 hV, ?_, ?_⟩
  · exact encloses_of_eq (encloses_sub s1 (encloses_mul hw hV)) (by rw [m1r, partRe]; ring)
  · exact encloses_of_eq (encloses_sub s2 (encloses_mul hw2 hU)) (by rw [m2r, partRe]; ring)
  · exact encloses_of_eq (encloses_add s4 (encloses_mul hw hU)) (by rw [m1i, partIm])
  · exact encloses_of_eq (encloses_sub s5 (encloses_mul hw2 hV)) (by rw [m2i, partIm]; ring)

/-! ### The loop and the result -/

/-- After every mode, the state encloses the parts of the terms of all modes at `x`. -/
theorem modeLoop_encloses {L a b : Float} {rre rim zrl zrh zil zih : Array Float}
    (hv : ValidSpectral L a b rre rim zrl zrh zil zih) (hs : rre.size ≤ 2 ^ 53) (ζ : ℤ → ℂ)
    (hζ : CoeffIn zrl zrh zil zih (rre.size / 2) ζ) {x : ℝ}
    (hx : x ∈ Set.Icc (value a.toBits) (value b.toBits)) :
    StateEncloses (modeLoop Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi L a b rre rim zrl zrh zil zih)
      (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ x rre.size := by
  have hn : rre.size < 2 ^ 64 := by omega
  have hK : rre.size.toUInt64 / 2 = UInt64.ofNat (rre.size / 2) := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_div, toNat_toUInt64 hn, ofNat_toNat (by omega)]
    rfl
  unfold modeLoop
  rw [hK]
  have := LeanExe.Dialect.loop_induction (n := rre.size.toUInt64) (init := zeroSpectral)
    (f := fun j s => modeStep Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi L ⟨0, a, b⟩ (UInt64.ofNat (rre.size / 2)) rre rim zrl
      zrh zil zih j s)
    (fun J s => StateEncloses s (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ x
      J)
    (by
      simp only [StateEncloses, partRe, partIm, Finset.range_zero, Finset.sum_empty, zeroSpectral]
      exact ⟨zero_encloses, zero_encloses, zero_encloses, zero_encloses, zero_encloses,
        zero_encloses⟩)
    (fun J s hJ ih => modeStep_encloses hv hs ζ hζ hx J (by rwa [toNat_toUInt64 hn] at hJ) s ih)
  rwa [toNat_toUInt64 hn] at this

/-- Over all `2 K + 1` modes, the partial sums are the parts of `S_m(x)`. -/
theorem parts_all (L : ℝ) (n : ℕ) (hodd : n % 2 = 1) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    partRe L (n / 2) R ζ m x n = (spectralSum L (n / 2) R ζ m x).re ∧
      partIm L (n / 2) R ζ m x n = (spectralSum L (n / 2) R ζ m x).im := by
  obtain ⟨hr, hi⟩ := spectralSum_parts L (n / 2) R ζ m x
  rw [hr, hi, show 2 * (n / 2) + 1 = n by omega]
  exact ⟨rfl, rfl⟩

theorem spectralJet_eq (L a b : Float) (rre rim zrl zrh zil zih : Array Float) :
    spectralJet L a b rre rim zrl zrh zil zih =
      if validSpectral L a b rre rim zrl zrh zil zih then
        modeLoop Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L a b
          rre rim zrl zrh zil zih
      else ⟨invalidJet, invalidJet⟩ := rfl

/-- **The relation of `spectralJet`** for arrays of at most `2^53` elements. -/
theorem spectralJet_spec (L a b : Float) (rre rim zrl zrh zil zih : Array Float)
    (h1 : rre.size ≤ 2 ^ 53) (h2 : rim.size < 2 ^ 64) (h3 : zrl.size < 2 ^ 64)
    (h4 : zrh.size < 2 ^ 64) (h5 : zil.size < 2 ^ 64) (h6 : zih.size < 2 ^ 64) :
    SpectralJetSpec L a b rre rim zrl zrh zil zih (spectralJet L a b rre rim zrl zrh zil zih) := by
  have hiff := validSpectral_iff (L := L) (a := a) (b := b) (rre := rre) (rim := rim) (zrl := zrl)
    (zrh := zrh) (zil := zil) (zih := zih) (by omega) h2 h3 h4 h5 h6
  rw [spectralJet_eq]
  by_cases hv : ValidSpectral L a b rre rim zrl zrh zil zih
  · rw [ite_eq_left (hiff.mpr hv)]
    have hst := modeLoop_status Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi L a b rre rim zrl zrh zil zih
    set r := modeLoop Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L
      a b rre rim zrl zrh zil zih with hr
    refine ⟨⟨fun hi => ?_, fun h => absurd hv h⟩, fun _ => hst, fun _ _ _ => hv, fun ζ hζ => ?_⟩
    · rcases hst r.re.val (by simp [parts]) with h | h <;> rw [hi.1.1] at h <;> exact absurd h (by decide)
    have hall := fun x hx => modeLoop_encloses hv h1 ζ hζ (x := x) hx
    have hodd := hv.2.2.2.2.2.1
    have hp := fun m x => parts_all (value L.toBits) rre.size hodd (mult rre rim (rre.size / 2)) ζ m x
    have henc : ∀ x ∈ Set.Icc (value a.toBits) (value b.toBits),
        Encloses r.re.val
          (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 0 x).re ∧
        Encloses r.re.d1
          (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 1 x).re ∧
        Encloses r.re.d2
          (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 2 x).re ∧
        Encloses r.im.val
          (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 0 x).im ∧
        Encloses r.im.d1
          (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 1 x).im ∧
        Encloses r.im.d2
          (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 2 x).im := by
      intro x hx
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hall x hx
      rw [(hp 0 x).1] at e0
      rw [(hp 1 x).1] at e1
      rw [(hp 2 x).1] at e2
      rw [(hp 0 x).2] at e3
      rw [(hp 1 x).2] at e4
      rw [(hp 2 x).2] at e5
      exact ⟨e0, e1, e2, e3, e4, e5⟩
    refine ⟨henc, fun hacc => ?_, fun hacc => ?_⟩
    · exact jetOn_re _ _ _ _ _ _ _ fun x hx =>
        ⟨(henc x hx).1 hacc.1, (henc x hx).2.1 hacc.2.1, (henc x hx).2.2.1 hacc.2.2⟩
    · exact jetOn_im _ _ _ _ _ _ _ fun x hx =>
        ⟨(henc x hx).2.2.2.1 hacc.1, (henc x hx).2.2.2.2.1 hacc.2.1,
          (henc x hx).2.2.2.2.2 hacc.2.2⟩
  · rw [ite_eq_right fun h => hv (hiff.mp h)]
    have h3' : ∀ I ∈ parts ⟨invalidJet, invalidJet⟩, I.status = 3 := by
      simp [parts, invalidJet]
    refine ⟨⟨fun _ => hv, fun _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩, fun h => absurd h hv,
      fun I hI h0 => absurd (h0.symm.trans (h3' I hI)) (by decide), fun ζ _ => ?_⟩
    have nz : ∀ I ∈ parts ⟨invalidJet, invalidJet⟩, ∀ y : ℝ, Encloses I y := fun I hI y h0 =>
      absurd (h0.symm.trans (h3' I hI)) (by decide)
    refine ⟨fun x _ => ⟨nz _ (by simp [parts]) _, nz _ (by simp [parts]) _,
      nz _ (by simp [parts]) _, nz _ (by simp [parts]) _, nz _ (by simp [parts]) _,
      nz _ (by simp [parts]) _⟩, fun hacc => absurd hacc.1 (by decide),
      fun hacc => absurd hacc.1 (by decide)⟩

/-- **Soundness for the true coefficients.**  For arrays of at most `2^53` elements, a period
`L > 0`, and any function `z` whose coefficients `zhat_k = (1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`,
`|k| ≤ K`, lie in the coefficient intervals: at every real point `x` of the cell, the intervals
`val`, `d1`, and `d2` of the real jet of `spectralJet`, when accepted, contain the real parts of
`S_m(x) = Σ_{|k| ≤ K} R_k zhat_k (2πik/L)^m e^(2πikx/L)` for `m = 0, 1, 2`, respectively, and those
of the imaginary jet the imaginary parts; and the real jet, when accepted, encloses `Re S_0` on the
cell in the sense of `JetOn`, and the imaginary jet `Im S_0`. -/
theorem spectralJet_sound (L a b : Float) (rre rim zrl zrh zil zih : Array Float)
    (h1 : rre.size ≤ 2 ^ 53) (h2 : rim.size < 2 ^ 64) (h3 : zrl.size < 2 ^ 64)
    (h4 : zrh.size < 2 ^ 64) (h5 : zil.size < 2 ^ 64) (h6 : zih.size < 2 ^ 64)
    (hL : 0 < value L.toBits) (z : ℝ → ℂ)
    (hz : CoeffIn zrl zrh zil zih (rre.size / 2) (zhat (value L.toBits) hL z)) :
    let r := spectralJet L a b rre rim zrl zrh zil zih
    let S := spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2))
      (zhat (value L.toBits) hL z)
    (∀ x ∈ Set.Icc (value a.toBits) (value b.toBits),
      Encloses r.re.val (S 0 x).re ∧ Encloses r.re.d1 (S 1 x).re ∧ Encloses r.re.d2 (S 2 x).re ∧
      Encloses r.im.val (S 0 x).im ∧ Encloses r.im.d1 (S 1 x).im ∧
      Encloses r.im.d2 (S 2 x).im) ∧
    (Accepted r.re → JetOn r.re (value a.toBits) (value b.toBits) fun x => (S 0 x).re) ∧
    (Accepted r.im → JetOn r.im (value a.toBits) (value b.toBits) fun x => (S 0 x).im) :=
  (spectralJet_spec L a b rre rim zrl zrh zil zih h1 h2 h3 h4 h5 h6).2.2.2 _ hz

end Library.Numerics.Fourier.Spectral
