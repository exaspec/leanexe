module

public import Library.Numerics.Interval.Radius
public import Library.Numerics.Float64.Trig.TrigSinCos
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

/-! ### Functions with the Lipschitz constant 1 -/

theorem lipschitz_sound {a : Interval} {m fm : Float} {f : ℝ → ℝ}
    (h : (lipschitz a m fm).status = 0) (hf : ∀ x y, |f x - f y| ≤ |x - y|)
    (hm : Finite m.toBits → F64SignedRounding.WithinSteps 1 (f (value m.toBits)) fm.toBits) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (lipschitz a m fm) (f x) := by
  simp only [lipschitz] at h ⊢
  by_cases hc : ((reach a m).status == 0 && (outward2 false fm).status == 0 &&
      (outward2 true fm).status == 0) = true
  · simp only [hc, ite_true] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hok, hl, hh, he⟩ := join_accepted h
    obtain ⟨fm', -, hr⟩ := reach_sound hc.1.1
    obtain ⟨-, wl⟩ := outward2_lower (hm fm') hc.1.2
    obtain ⟨-, wu⟩ := outward2_upper (hm fm') hc.2
    obtain ⟨-, -, sl⟩ := outSub_accepted hl
    obtain ⟨-, -, sh⟩ := outAdd_accepted hh
    obtain ⟨fl, bl⟩ := lower sl
    obtain ⟨fh, bh⟩ := upper sh
    refine ⟨beq_iff_eq.mp hok, fun x hx => ?_⟩
    rw [he]
    have hd := abs_le.mp ((hf x (value m.toBits)).trans (hr x hx.2.2.2.1 hx.2.2.2.2))
    exact ⟨rfl, fl, fh, by linarith [hd.1], by linarith [hd.2]⟩
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

theorem unit_bounds : value (-1.0 : Float).toBits = -1 ∧ value (1.0 : Float).toBits = 1 :=
  ⟨by rw [(neg_value one_value.1).2, one_value.2], one_value.2⟩

theorem sinI_sound {a : Interval} (h : (sinI Trig.invPi Trig.halfPi a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (sinI Trig.invPi Trig.halfPi a) (Real.sin x) := by
  simp only [sinI] at h ⊢
  obtain ⟨hs, hc⟩ := clamp_sound h
  obtain ⟨sa, hl⟩ := lipschitz_sound hs Real.abs_sin_sub_sin_le
    (fun hm => Trig.TrigSinCos.sin_within (mid a) hm)
  refine ⟨sa, fun x hx => hc _ (hl x hx) ?_ ?_⟩
  · rw [unit_bounds.1]; exact Real.neg_one_le_sin x
  · rw [unit_bounds.2]; exact Real.sin_le_one x

theorem cosI_sound {a : Interval} (h : (cosI Trig.invPi Trig.halfPi a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (cosI Trig.invPi Trig.halfPi a) (Real.cos x) := by
  simp only [cosI] at h ⊢
  obtain ⟨hs, hc⟩ := clamp_sound h
  obtain ⟨sa, hl⟩ := lipschitz_sound hs Real.abs_cos_sub_cos_le
    (fun hm => Trig.TrigSinCos.cos_within (mid a) hm)
  refine ⟨sa, fun x hx => hc _ (hl x hx) ?_ ?_⟩
  · rw [unit_bounds.1]; exact Real.neg_one_le_cos x
  · rw [unit_bounds.2]; exact Real.cos_le_one x

theorem encloses_sinI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (sinI Trig.invPi Trig.halfPi a) (Real.sin x) := fun h => by
  obtain ⟨sa, hc⟩ := sinI_sound h
  exact hc x (ha sa)

theorem encloses_cosI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (cosI Trig.invPi Trig.halfPi a) (Real.cos x) := fun h => by
  obtain ⟨sa, hc⟩ := cosI_sound h
  exact hc x (ha sa)

end Library.Numerics.Interval
