module

public import Library.Numerics.Filters.Kalman.Proof
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

namespace Library.Numerics.Filters.Kalman
open Library.Numerics.Interval

noncomputable def realOf (x : Float) : ℝ := CodeLib.IEEE64.value x.toBits

theorem binary64_laws : Laws realOf Encloses where
  pt _ h := (point_sound h).2
  plus := encloses_add
  prod := encloses_mul
  quot := encloses_div
  clip ha hx h := by
    obtain ⟨ok, hc⟩ := clamp_sound h
    exact hc _ (ha ok) (zero_lit_value.2.trans_le hx) (ha ok).2.2.2.2

theorem run_contains (x p q r : Float) (zs : Array Float)
    (hp : 0 ≤ realOf p) (hq : 0 ≤ realOf q) (hr : 0 < realOf r)
    (ok : (run x p q r zs).status = 0) :
    let m := Model.run (realOf q) (realOf r) ⟨realOf x, realOf p⟩ (zs.toList.map realOf)
    Contains (run x p q r zs).mean m.mean ∧
      Contains (run x p q r zs).variance m.variance ∧ 0 ≤ m.variance := by
  obtain ⟨a, b, c, d, e⟩ := run_sound binary64_laws x p q r zs hp hq hr ok
  exact ⟨c a, d b, e⟩

#print axioms run_contains
end Library.Numerics.Filters.Kalman
