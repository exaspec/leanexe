module

public import DirectX86.ControlSafe
public import DirectX86.ControlMotion
public import DirectX86.ControlFlatRoute

/-! Empty-result blocks, including a conditional exit to the end of
the current block. Only the untaken branch runs the remaining body. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {pos entry arity k n off check last : Nat}
    {body : List UInt8} {g p x y : Program} {lim : Depth} {pred : Condition}

theorem Safe.scope (h : Safe m k 0 p lim) : Safe m k 0 [.block 0 0 p [] []] lim := by
  intro α host st fuel ws limit ends
  cases fuel with
  | zero => simp [exec, execOne.eq_def] at ends
  | succ f =>
    simp only [exec, execOne.eq_def] at ends ⊢
    have ok : exec f m st (frame k 0 ws) p host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨us, eq⟩ := h (Depth.down limit (Nat.le_succ _)) ok
    rw [eq]
    exact ⟨us, rfl⟩

theorem Motion.scope (h : Motion m im e pos entry arity k n body off last 0 p x lim) :
    Motion m im e pos entry arity k n body off last 0 [.block 0 0 p [] []] x lim := by
  intro α host st fuel L a v ws limit ct av start
  cases fuel with
  | zero => simp [Follows, exec, execOne.eq_def]
  | succ f =>
    apply Follows.single
    apply block
    refine (h (fuel := f) (Depth.down limit (Nat.le_succ _)) ct av start).bind ?_
    intro out d z post
    cases out with
    | Fallthrough =>
      obtain ⟨rfl, vs, rfl, atD⟩ := post
      exact .done ⟨rfl, vs, rfl, atD⟩
    | _ => exact False.elim post

namespace Flat

theorem guarded (a : Uniform g) (b : Uniform p) :
    Uniform (Control.guarded g p pred) :=
  cons (block (append a (cons (predicate pred) (cons (breakIf 0) b)))) empty

end Flat

theorem Safe.guarded (guardCode : Safe m k pred.height g lim) (update : Safe m k 0 p lim) :
    Safe m k 0 (Control.guarded g p pred) lim := by
  intro α host st fuel ws limit ends
  cases fuel with
  | zero => simp [Control.guarded, exec, execOne.eq_def] at ends
  | succ f =>
    simp only [Control.guarded, exec, execOne.eq_def] at ends ⊢
    rw [exec_append] at ends ⊢
    have ok : exec f m st (frame k 0 ws) g host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    have bound := Depth.down limit (Nat.le_succ _)
    obtain ⟨us, eq⟩ := guardCode bound ok
    cases f with
    | zero => simp [eq, exec, execOne.eq_def] at ends
    | succ f =>
      simp only [eq, compareExec] at ends ⊢
      by_cases zero : pred.test (us k) (us (k+1)) = 0
      · have skip : exec (f+1) m st ⟨arguments k us, [], [.i32 (pred.test (us k) (us (k+1)))]⟩
            (.br_if 0 :: p) host = exec (f+1) m st (frame k 0 us) p host := by
          rw [exec, execOne.eq_def]
          simp only [zero]
          rfl
        rw [skip] at ends ⊢
        have next : exec (f+1) m st (frame k 0 us) p host ≠ .OutOfFuel := by
          intro bad
          rw [bad] at ends
          exact ends rfl
        obtain ⟨vs, step⟩ := update bound next
        rw [step]
        exact ⟨vs, rfl⟩
      · refine ⟨us, ?_⟩
        rw [exec, execOne.eq_def]
        simp [frame, Linear.values]

#print axioms Safe.scope
#print axioms Motion.scope
#print axioms Safe.guarded

end LeanExe.X86.Native.Control
