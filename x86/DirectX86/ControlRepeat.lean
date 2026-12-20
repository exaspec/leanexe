module

public import DirectX86.ControlGuarded

/-! A loop with the conditional branch at the bottom executes the
prefix at least once. The same source fuel controls every restart. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot

variable {m : Module} {lim : Depth} {k : Nat} {p : Program}
    {α : Type} {st : Store α} {host : HostEnv α} {ws : Words} {fuel : Nat}
    {pred : Condition}

namespace Flat

theorem repeatWhile (h : Uniform p) : Uniform [postLoop p pred] :=
  cons (loop (append h (cons (predicate pred) (cons (breakIf 0) empty)))) empty

end Flat

theorem postStep (run : Safe m k pred.height p lim) (limit : lim.allows fuel)
    (ends : exec fuel m st (frame k 0 ws) (p ++ [pred.op, .br_if 0]) host ≠ .OutOfFuel) :
    ∃ us, exec fuel m st (frame k 0 ws) (p ++ [pred.op, .br_if 0]) host =
        .Fallthrough st (frame k 0 us) ∨
      exec fuel m st (frame k 0 ws) (p ++ [pred.op, .br_if 0]) host =
        .Break 0 st (frame k 0 us) := by
  cases fuel with
  | zero => cases p <;> simp [exec, execOne.eq_def] at ends
  | succ f =>
    rw [exec_append] at ends ⊢
    have ok : exec (f+1) m st (frame k 0 ws) p host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨us, next⟩ := run limit ok
    simp only [next, compareExec]
    refine ⟨us, ?_⟩
    rw [exec, execOne.eq_def]
    by_cases zero : pred.test (us k) (us (k+1)) = 0 <;>
      simp [zero, exec, frame, Linear.values]

theorem postSafe (run : Safe m k pred.height p lim) (limit : lim.allows fuel)
    (ends : execOne fuel m st (frame k 0 ws) (postLoop p pred) host ≠ .OutOfFuel) :
    ∃ us, execOne fuel m st (frame k 0 ws) (postLoop p pred) host =
      .Fallthrough st (frame k 0 us) := by
  induction fuel generalizing ws with
  | zero => simp [execOne.eq_def] at ends
  | succ f ih =>
    rw [postLoop, execOne_loop_succ] at ends ⊢
    have ok : exec f m st (frame k 0 ws) (p ++ [pred.op, .br_if 0]) host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    have down := Depth.down limit (Nat.le_succ _)
    obtain ⟨us, stop | back⟩ := postStep run down ok
    · rw [stop]
      exact ⟨us, rfl⟩
    · rw [back] at ends ⊢
      exact ih (ws := us) down ends

theorem Safe.repeatWhile (run : Safe m k pred.height p lim) :
    Safe m k 0 [postLoop p pred] lim := by
  intro α host st fuel ws limit ends
  rw [exec] at ends ⊢
  have ok : execOne fuel m st (frame k 0 ws) (postLoop p pred) host ≠ .OutOfFuel := by
    intro bad
    rw [bad] at ends
    exact ends rfl
  obtain ⟨us, step⟩ := postSafe run limit ok
  rw [step]
  exact ⟨us, by simp [exec]⟩

#print axioms Flat.repeatWhile
#print axioms postStep
#print axioms postSafe
#print axioms Safe.repeatWhile

end LeanExe.X86.Native.Control
