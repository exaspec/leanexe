module

public import Library.Numerics.Interval.Functions
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section
namespace Library.Numerics.Interval
open LeanExe.ProofKit Library.Numerics.Bounds
open CodeLib.IEEE64 (value Finite)

/-- A successful radius calculation bounds the distance from any point
of the interval to the given finite center. -/
theorem reach_sound {a : Interval} {m : Float} (h : (reach a m).status = 0) :
    Finite m.toBits ∧ Finite (reach a m).value.toBits ∧
      ∀ x, value a.lo.toBits ≤ x → x ≤ value a.hi.toBits →
        |x - value m.toBits| ≤ value (reach a m).value.toBits := by
  simp only [reach] at h ⊢
  by_cases hc : ((outSub true a.hi m).status == 0 && (outSub true m a.lo).status == 0) = true
  · simp only [hc, ite_true]
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨-, fm, su⟩ := outSub_accepted hc.1
    obtain ⟨-, -, sd⟩ := outSub_accepted hc.2
    obtain ⟨fu, bu⟩ := upper su
    obtain ⟨fd, bd⟩ := upper sd
    obtain ⟨f, v⟩ := fmax_value fu fd
    refine ⟨fm, f, fun x h1 h2 => ?_⟩
    rw [v, abs_le]
    constructor
    · linarith [le_max_right (value (outSub true a.hi m).value.toBits)
        (value (outSub true m a.lo).value.toBits)]
    · linarith [le_max_left (value (outSub true a.hi m).value.toBits)
        (value (outSub true m a.lo).value.toBits)]
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

end Library.Numerics.Interval
