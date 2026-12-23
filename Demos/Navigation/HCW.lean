module

public import Demos.Navigation.Enclosure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

open Library.Numerics.Float64
open CodeLib.IEEE64 (value)

private theorem pt2 : Encloses (point 2.0) 2 := by
  have hb : (2.0 : Float).toBits = 0x4000000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 * 2 ^ 1074 := by decide +kernel
  have e : realOf 2.0 = 2 := by
    simp only [realOf, hb, value, hs]
    push_cast
    norm_num
  exact e ▸ binary64_laws.pt 2.0

private theorem pt3 : Encloses (point 3.0) 3 := by
  have hb : (3.0 : Float).toBits = 0x4008000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4008000000000000 = 3 * 2 ^ 1074 := by decide +kernel
  have e : realOf 3.0 = 3 := by
    simp only [realOf, hb, value, hs]
    push_cast
    norm_num
  exact e ▸ binary64_laws.pt 3.0

private theorem pt4 : Encloses (point 4.0) 4 := by
  have hb : (4.0 : Float).toBits = 0x4010000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4010000000000000 = 4 * 2 ^ 1074 := by decide +kernel
  have e : realOf 4.0 = 4 := by
    simp only [realOf, hb, value, hs]
    push_cast
    norm_num
  exact e ▸ binary64_laws.pt 4.0

private theorem pt6 : Encloses (point 6.0) 6 := by
  have hb : (6.0 : Float).toBits = 0x4018000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4018000000000000 = 6 * 2 ^ 1074 := by decide +kernel
  have e : realOf 6.0 = 6 := by
    simp only [realOf, hb, value, hs]
    push_cast
    norm_num
  exact e ▸ binary64_laws.pt 6.0

/-- HCW state transition in radial, along-track and cross-track order,
followed by the three velocities and the fixed augmented coordinate. -/
noncomputable def flow (n dt : ℝ) : Mat 7 7 := fun i j =>
  let t := slot i j
  let u := n * dt
  let s := Real.sin u
  let c := Real.cos u
  let a := 1 - c
  let b := s / n
  let e := 2 / n * a
  if t == 0 then 4 - 3 * c
  else if t == 3 then b
  else if t == 4 then e
  else if t == 7 then 6 * (s - u)
  else if t == 8 then 1
  else if t == 10 then -e
  else if t == 11 then (4 * s - 3 * u) / n
  else if t == 16 then c
  else if t == 19 then b
  else if t == 21 then 3 * n * s
  else if t == 24 then c
  else if t == 25 then 2 * s
  else if t == 28 then -(6 * n * a)
  else if t == 31 then -(2 * s)
  else if t == 32 then 4 * c - 3
  else if t == 37 then -(n * s)
  else if t == 40 then c
  else if t == 48 then 1
  else 0

theorem flow_last (n dt : ℝ) (j : Fin 7) : flow n dt 6 j = if j = 6 then 1 else 0 := by
  fin_cases j <;> norm_num [flow, slot, ix]

private theorem select_entry {p : Prop} [Decidable p] {a b : Interval} {x y : ℝ}
    (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (if p then a else b) (if p then x else y) := by
  split
  · exact ha
  · exact hb

theorem transition_of_trig (rate dt : Float)
    (hs : Encloses (sinI Trig.invPi Trig.halfPi (mul (point rate) (point dt)))
      (Real.sin (realOf rate * realOf dt)))
    (hc : Encloses (cosI Trig.invPi Trig.halfPi (mul (point rate) (point dt)))
      (Real.cos (realOf rate * realOf dt))) :
    Covers (transition rate dt) (flow (realOf rate) (realOf dt)) := by
  have hn := binary64_laws.pt rate
  have hu := encloses_mul hn (binary64_laws.pt dt)
  have one : Encloses (point 1.0) 1 := by
    have e : realOf 1.0 = 1 := one_value.2
    exact e ▸ binary64_laws.pt 1.0
  have ha := encloses_sub one hc
  have hb := encloses_div hs hn
  have he := encloses_mul (encloses_div pt2 hn) ha
  intro i j
  unfold at7 transition transitionWith flow
  rw [lookup7 _ i j]
  refine select_entry (encloses_sub pt4 (encloses_mul pt3 hc)) ?_
  refine select_entry (hb) ?_
  refine select_entry (he) ?_
  refine select_entry (encloses_mul pt6 (encloses_sub hs hu)) ?_
  refine select_entry (one) ?_
  refine select_entry (encloses_neg he) ?_
  refine select_entry (encloses_div (encloses_sub (encloses_mul pt4 hs) (encloses_mul pt3 hu)) hn) ?_
  refine select_entry (hc) ?_
  refine select_entry (hb) ?_
  refine select_entry (encloses_mul (encloses_mul pt3 hn) hs) ?_
  refine select_entry (hc) ?_
  refine select_entry (encloses_mul pt2 hs) ?_
  refine select_entry (encloses_neg (encloses_mul (encloses_mul pt6 hn) ha)) ?_
  refine select_entry (encloses_neg (encloses_mul pt2 hs)) ?_
  refine select_entry (encloses_sub (encloses_mul pt4 hc) pt3) ?_
  refine select_entry (encloses_neg (encloses_mul hn hs)) ?_
  refine select_entry (hc) ?_
  refine select_entry (one) ?_
  exact zero_pt

#print axioms transition_of_trig
end Demos.Navigation
