module

public import Library.Numerics.Interval.Cells.Spec
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
The outward-rounded steps of `part`.  An accepted step `outAdd`, `outSub`, or `outMul` lies on its
side of the exact result `s` and within `|s| / 2^51 + 2 e + 2^-1074` of it, where `e` is 0 for a sum
or difference and `η = 2^-1075` for a product (`add_step`, `sub_step`, `mul_step`), and a step on
finite operands is accepted when `(1 + u) |s| + e < 2^900` (`add_accepts`, `sub_accepts`,
`mul_accepts`).  The bounds come from the relative error of a rounded result
(`Library.Numerics.Polynomial.Rounding.add_rel`, `Library.Numerics.Polynomial.Rounding.sub_rel`,
`Library.Numerics.Polynomial.Rounding.mul_rel`) and the gap to the adjacent word (`nextUp_dist`,
`nextDown_dist`).  `part_sound`, `part_near`, and `part_accepts` state the inclusion of the exact
bound, the distance from it, and the acceptance of the enclosure over `[xl, e]`.
-/

namespace Library.Numerics.Interval.Cells

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (nextUp_dist nextDown_dist neighbors_finite)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)

set_option exponentiation.threshold 4096

/-! ### One outward step -/

theorem outward_finite {up : Bool} {ok : Prop} {w : UInt64} {s : ℝ} {c : Checked}
    (o : Outward up ok w s c) (hc : c.status = 0) : ok ∧ Finite w ∧ Finite c.value.toBits := by
  obtain ⟨hok, hw, hn⟩ := o.1.mp hc
  exact ⟨hok, hw, (o.2 hc).1 ▸ hn⟩

/-- An accepted outward step from the rounding `w` of `s` with `|w - s| ≤ u |s| + e` lies within
`|s| / 2^51 + 2 e + 2^-1074` of `s`. -/
theorem outward_dist {up : Bool} {ok : Prop} {w : UInt64} {s e : ℝ} {c : Checked}
    (o : Outward up ok w s c) (hc : c.status = 0) (hr : |value w - s| ≤ u * |s| + e)
    (he : 0 ≤ e) : |value c.value.toBits - s| ≤ |s| / 2 ^ 51 + 2 * e + 1 / 2 ^ 1074 := by
  obtain ⟨-, hw, -⟩ := outward_finite o hc
  have hd : |value (F64Outward.neighbor up w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
    cases up
    · exact nextDown_dist hw
    · exact nextUp_dist hw
  rw [(o.2 hc).1]
  have hu : u = 1 / 2 ^ 53 := u_eq
  rw [hu] at hr
  have hwv : |value w| ≤ (1 + 1 / 2 ^ 53) * |s| + e := by
    have := abs_sub_abs_le_abs_sub (value w) s
    linarith
  have h1 := abs_sub_le (value (F64Outward.neighbor up w)) (value w) s
  have h2 : |value w| / 2 ^ 52 ≤ ((1 + 1 / 2 ^ 53) * |s| + e) / 2 ^ 52 :=
    div_le_div_of_nonneg_right hwv (by positivity)
  have hs := abs_nonneg s
  have : ((1 + 1 / 2 ^ 53) * |s| + e) / 2 ^ 52 + 1 / 2 ^ 53 * |s| ≤ |s| / 2 ^ 51 + e := by
    have : ((1 + 1 / 2 ^ 53) * |s| + e) / 2 ^ 52 + 1 / 2 ^ 53 * |s| =
        |s| * ((1 + 1 / 2 ^ 53) / 2 ^ 52 + 1 / 2 ^ 53) + e / 2 ^ 52 := by ring
    rw [this]
    have hc1 : (1 + 1 / 2 ^ 53 : ℝ) / 2 ^ 52 + 1 / 2 ^ 53 ≤ 1 / 2 ^ 51 := by norm_num
    have hc2 : e / 2 ^ 52 ≤ e := div_le_self he (by norm_num)
    have := mul_le_mul_of_nonneg_left hc1 hs
    linarith
  linarith

/-- An outward step from the finite rounding `w` of `s` with `|w - s| ≤ u |s| + e` is accepted
when `ok` holds and `(1 + u) |s| + e < 2^900`. -/
theorem outward_accepts {up : Bool} {ok : Prop} {w : UInt64} {s e : ℝ} {c : Checked}
    (o : Outward up ok w s c) (hok : ok) (hw : Finite w) (hr : |value w - s| ≤ u * |s| + e)
    (hb : (1 + u) * |s| + e < 2 ^ 900) : c.status = 0 := by
  have hwv : |value w| ≤ (1 + u) * |s| + e := by
    have := abs_sub_abs_le_abs_sub (value w) s
    linarith
  obtain ⟨fu, fd⟩ := neighbors_finite hw (hwv.trans_lt hb)
  exact o.1.mpr ⟨hok, hw, by cases up <;> assumption⟩

theorem outward_side {up : Bool} {ok : Prop} {w : UInt64} {s : ℝ} {c : Checked}
    (o : Outward up ok w s c) (hc : c.status = 0) :
    if up then s ≤ value c.value.toBits else value c.value.toBits ≤ s :=
  (o.2 hc).2

theorem threshold_of {s e : ℝ} (he : 0 ≤ e) (h : (1 + u) * |s| + e < 2 ^ 900) :
    |s| < 2 ^ 1024 - 2 ^ 970 := by
  have : |s| ≤ (1 + u) * |s| := le_mul_of_one_le_left (abs_nonneg s) (by linarith [u_nonneg])
  have : (2 : ℝ) ^ 900 < 2 ^ 1024 - 2 ^ 970 := by norm_num
  linarith

/-! ### The steps of `part` -/

/-- An accepted outward sum has finite operands and a finite value on its side of the exact sum,
within `|a + b| / 2^51 + 2^-1074` of it. -/
theorem add_step {up : Bool} {a b : Float} (h : (outAdd up a b).status = 0) :
    Finite a.toBits ∧ Finite b.toBits ∧ Finite (outAdd up a b).value.toBits ∧
      (if up then value a.toBits + value b.toBits ≤ value (outAdd up a b).value.toBits
        else value (outAdd up a b).value.toBits ≤ value a.toBits + value b.toBits) ∧
      |value (outAdd up a b).value.toBits - (value a.toBits + value b.toBits)| ≤
        |value a.toBits + value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have o := outAdd_outward up a b
  obtain ⟨⟨fa, fb⟩, hw, hf⟩ := outward_finite o h
  have hr := Library.Numerics.Polynomial.Rounding.add_rel fa fb hw
  have hd := outward_dist o h (e := 0) (by simpa using hr) le_rfl
  exact ⟨fa, fb, hf, outward_side o h, by simpa using hd⟩

theorem sub_step {up : Bool} {a b : Float} (h : (outSub up a b).status = 0) :
    Finite a.toBits ∧ Finite b.toBits ∧ Finite (outSub up a b).value.toBits ∧
      (if up then value a.toBits - value b.toBits ≤ value (outSub up a b).value.toBits
        else value (outSub up a b).value.toBits ≤ value a.toBits - value b.toBits) ∧
      |value (outSub up a b).value.toBits - (value a.toBits - value b.toBits)| ≤
        |value a.toBits - value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have o := outSub_outward up a b
  obtain ⟨⟨fa, fb⟩, hw, hf⟩ := outward_finite o h
  have hr := Library.Numerics.Polynomial.Rounding.sub_rel fa fb hw
  have hd := outward_dist o h (e := 0) (by simpa using hr) le_rfl
  exact ⟨fa, fb, hf, outward_side o h, by simpa using hd⟩

theorem mul_step {up : Bool} {a b : Float} (h : (outMul up a b).status = 0) :
    Finite a.toBits ∧ Finite b.toBits ∧ Finite (outMul up a b).value.toBits ∧
      (if up then value a.toBits * value b.toBits ≤ value (outMul up a b).value.toBits
        else value (outMul up a b).value.toBits ≤ value a.toBits * value b.toBits) ∧
      |value (outMul up a b).value.toBits - value a.toBits * value b.toBits| ≤
        |value a.toBits * value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  have o := outMul_outward up a b
  obtain ⟨⟨fa, fb⟩, hw, hf⟩ := outward_finite o h
  have hr := Library.Numerics.Polynomial.Rounding.mul_rel fa fb hw
  have hd := outward_dist o h hr η_nonneg
  have : (2 : ℝ) * η + 1 / 2 ^ 1074 = 1 / 2 ^ 1073 := by rw [η_eq]; norm_num
  exact ⟨fa, fb, hf, outward_side o h, by linarith⟩

theorem add_accepts (up : Bool) {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : (1 + u) * |value a.toBits + value b.toBits| < 2 ^ 900) : (outAdd up a b).status = 0 := by
  obtain ⟨hw, hr⟩ := F64TopPack.add_real_relative_top _ _ ha hb
    (threshold_of le_rfl (by simpa using h))
  exact outward_accepts (outAdd_outward up a b) ⟨ha, hb⟩ hw (e := 0) (by simpa using hr)
    (by simpa using h)

theorem sub_accepts (up : Bool) {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : (1 + u) * |value a.toBits - value b.toBits| < 2 ^ 900) : (outSub up a b).status = 0 := by
  obtain ⟨hw, hr⟩ := F64TopPack.sub_real_relative_top _ _ ha hb
    (threshold_of le_rfl (by simpa using h))
  exact outward_accepts (outSub_outward up a b) ⟨ha, hb⟩ hw (e := 0) (by simpa using hr)
    (by simpa using h)

theorem mul_accepts (up : Bool) {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : (1 + u) * |value a.toBits * value b.toBits| + η < 2 ^ 900) :
    (outMul up a b).status = 0 := by
  obtain ⟨hw, hr⟩ := F64TopMul.mul_real_top _ _ ha hb (threshold_of η_nonneg h)
  exact outward_accepts (outMul_outward up a b) ⟨ha, hb⟩ hw hr h

/-! ### The enclosure over `[xl, e]` -/

theorem part_status (xl e l w s : Float) :
    (part xl e l w s).status = 0 ∨ (part xl e l w s).status = 3 := by
  unfold part
  dsimp only
  split <;> simp

/-- An accepted `part` is the pair of the outward steps, each accepted. -/
theorem part_accepted {xl e l w s : Float} (h : (part xl e l w s).status = 0) :
    (outSub true e xl).status = 0 ∧ (outMul true s (outSub true e xl).value).status = 0 ∧
      (outSub false l (outMul true s (outSub true e xl).value).value).status = 0 ∧
      (outAdd true w (outMul true s (outSub true e xl).value).value).status = 0 ∧
      (part xl e l w s).lo = (outSub false l (outMul true s (outSub true e xl).value).value).value ∧
      (part xl e l w s).hi = (outAdd true w (outMul true s (outSub true e xl).value).value).value := by
  unfold part at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [ite_eq_left (by simp [hc])]
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, rfl, rfl⟩
  · exact absurd h (by decide)

/-- An accepted enclosure over `[xl, e]` with a slope bound `s ≥ 0` has finite ends that hold the
exact bound `[l - s (e - xl), u + s (e - xl)]`, and when `xl ≤ e` each end lies within `slack` of
the exact end. -/
theorem part_sound {xl e l w s : Float} (h : (part xl e l w s).status = 0)
    (hs : 0 ≤ value s.toBits) (hd : value xl.toBits ≤ value e.toBits) :
    Near (part xl e l w s).lo (part xl e l w s).hi (value l.toBits) (value w.toBits)
      (value s.toBits) (value e.toBits - value xl.toBits) := by
  obtain ⟨hD, hP, hL, hH, eL, eH⟩ := part_accepted h
  rw [eL, eH]
  obtain ⟨-, -, -, sD, dD⟩ := sub_step hD
  obtain ⟨-, -, -, sP, dP⟩ := mul_step hP
  obtain ⟨-, -, fL, sL, dL⟩ := sub_step hL
  obtain ⟨-, -, fH, sH, dH⟩ := add_step hH
  simp only [ite_true, Bool.false_eq_true, ite_false] at sD sP sL sH
  set d := value e.toBits - value xl.toBits
  set S := value s.toBits
  set vD := value (outSub true e xl).value.toBits
  set vP := value (outMul true s (outSub true e xl).value).value.toBits
  have hd0 : 0 ≤ d := sub_nonneg.mpr hd
  have hD0 : 0 ≤ vD := hd0.trans sD
  have hSD : 0 ≤ S * vD := mul_nonneg hs hD0
  have hP0 : 0 ≤ vP := hSD.trans sP
  rw [abs_of_nonneg hd0] at dD
  rw [abs_of_nonneg hSD] at dP
  have uD : vD ≤ d * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
    have := (abs_le.mp dD).2; linarith
  have uP : vP ≤ S * vD * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
    have := (abs_le.mp dP).2; linarith
  have uSD : S * vD ≤ S * (d * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :=
    mul_le_mul_of_nonneg_left uD hs
  have uP' : vP ≤ S * d * (1 + 1 / 2 ^ 51) ^ 2 + S * (1 + 1 / 2 ^ 51) / 2 ^ 1074 +
      1 / 2 ^ 1073 := by
    have := mul_le_mul_of_nonneg_right uSD (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51)
    nlinarith
  have lSD : S * d ≤ S * vD := mul_le_mul_of_nonneg_left sD hs
  have hSd : 0 ≤ S * d := mul_nonneg hs hd0
  have hl := abs_nonneg (value l.toBits)
  have hu := abs_nonneg (value w.toBits)
  have aL : |value l.toBits - vP| ≤ |value l.toBits| + vP := by
    have := abs_sub (value l.toBits) vP; rwa [abs_of_nonneg hP0] at this
  have aH : |value w.toBits + vP| ≤ |value w.toBits| + vP := by
    have := abs_add_le (value w.toBits) vP; rwa [abs_of_nonneg hP0] at this
  have lL := (abs_le.mp dL).1
  have uH := (abs_le.mp dH).2
  refine ⟨fL, fH, ?_, ?_, ?_, ?_⟩
  · simp only [slack]; linarith
  · linarith
  · linarith
  · simp only [slack]; linarith

theorem lt900 {a k : ℝ} (ha : |a| ≤ k) (hk : (1 + 1 / 2 ^ 53) * k < 2 ^ 900) :
    (1 + u) * |a| < 2 ^ 900 := by
  have h1 : (1 + u) * |a| ≤ (1 + 1 / 2 ^ 53) * k :=
    mul_le_mul (by rw [u_eq]) ha (abs_nonneg a) (by norm_num)
  linarith

theorem lt900η {a k : ℝ} (ha : |a| ≤ k) (hk : (1 + 1 / 2 ^ 53) * k + 1 / 2 ^ 1075 < 2 ^ 900) :
    (1 + u) * |a| + η < 2 ^ 900 := by
  have h1 : (1 + u) * |a| ≤ (1 + 1 / 2 ^ 53) * k :=
    mul_le_mul (by rw [u_eq]) ha (abs_nonneg a) (by norm_num)
  rw [η_eq]
  linarith

/-- An enclosure over `[xl, e]` of finite words with `|xl|, |e|, |s| ≤ 2^440` and
`|l|, |u| ≤ 2^890` is accepted. -/
theorem part_accepts {xl e l w s : Float} (fxl : Finite xl.toBits) (fe : Finite e.toBits)
    (fl : Finite l.toBits) (fw : Finite w.toBits) (fs : Finite s.toBits)
    (bxl : |value xl.toBits| ≤ 2 ^ 440) (be : |value e.toBits| ≤ 2 ^ 440)
    (bs : |value s.toBits| ≤ 2 ^ 440) (bl : |value l.toBits| ≤ 2 ^ 890)
    (bw : |value w.toBits| ≤ 2 ^ 890) : (part xl e l w s).status = 0 := by
  have bd : |value e.toBits - value xl.toBits| ≤ 2 ^ 441 := by
    have := abs_sub (value e.toBits) (value xl.toBits); linarith
  have hD : (outSub true e xl).status = 0 :=
    sub_accepts true fe fxl (lt900 bd (by norm_num))
  obtain ⟨-, -, fD, -, dD⟩ := sub_step hD
  set vD := value (outSub true e xl).value.toBits
  have bD : |vD| ≤ 2 ^ 442 := by
    have := abs_sub_abs_le_abs_sub vD (value e.toBits - value xl.toBits)
    have : |value e.toBits - value xl.toBits| / 2 ^ 51 ≤ 2 ^ 441 / 2 ^ 51 :=
      div_le_div_of_nonneg_right bd (by positivity)
    norm_num at *
    linarith
  have bsD : |value s.toBits * vD| ≤ 2 ^ 882 := by
    rw [abs_mul]
    calc |value s.toBits| * |vD| ≤ 2 ^ 440 * 2 ^ 442 :=
          mul_le_mul bs bD (abs_nonneg _) (by positivity)
      _ = 2 ^ 882 := by norm_num
  have hP : (outMul true s (outSub true e xl).value).status = 0 :=
    mul_accepts true fs fD (lt900η bsD (by norm_num))
  obtain ⟨-, -, fP, -, dP⟩ := mul_step hP
  set vP := value (outMul true s (outSub true e xl).value).value.toBits
  have bP : |vP| ≤ 2 ^ 883 := by
    have := abs_sub_abs_le_abs_sub vP (value s.toBits * vD)
    have : |value s.toBits * vD| / 2 ^ 51 ≤ 2 ^ 882 / 2 ^ 51 :=
      div_le_div_of_nonneg_right bsD (by positivity)
    norm_num at *
    linarith
  have bL : |value l.toBits - vP| ≤ 2 ^ 891 := by
    have := abs_sub (value l.toBits) vP; linarith
  have bH : |value w.toBits + vP| ≤ 2 ^ 891 := by
    have := abs_add_le (value w.toBits) vP; linarith
  have hL : (outSub false l (outMul true s (outSub true e xl).value).value).status = 0 :=
    sub_accepts false fl fP (lt900 bL (by norm_num))
  have hH : (outAdd true w (outMul true s (outSub true e xl).value).value).status = 0 :=
    add_accepts true fw fP (lt900 bH (by norm_num))
  unfold part
  dsimp only
  rw [ite_eq_left (by simp [hD, hP, hL, hH])]

end Library.Numerics.Interval.Cells
