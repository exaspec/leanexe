module

public import DirectX86.ControlExitJoin

/-! A result block consumes local breaks and decrements every escaping
label. Fallthrough and a branch to this block meet at its end address. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {lim : Depth}
    {pos entry arity k n off last depth : Nat} {body : List UInt8}
    {labels : List Nat} {p x : Program}

theorem Settles.scope (inner : Settles m k (depth+1) p lim) :
    Settles m k depth [.block 0 1 p [] [.i64]] lim := by
  intro α host st fuel ws limit ends
  cases fuel with
  | zero => simp [exec, execOne.eq_def] at ends
  | succ f =>
    simp only [exec, execOne.eq_def] at ends ⊢
    have ok : exec f m st (frame k 0 ws) p host ≠ .OutOfFuel := by
      intro h
      rw [h] at ends
      exact ends rfl
    obtain ⟨us, final⟩ := inner (Depth.down limit (Nat.le_succ _)) ok
    refine ⟨us, ?_⟩
    generalize exec f m st (frame k 0 ws) p host = out at final ⊢
    cases final with
    | normal => exact .normal
    | ret => exact .ret
    | @branch _ j h =>
      cases j with
      | zero => exact .normal
      | succ j => exact .branch (Nat.le_of_succ_le_succ h)

theorem Delivers.scope
    (inner : Delivers m im e pos entry arity k n body off last (last :: labels) p x lim) :
    Delivers m im e pos entry arity k n body off last labels [.block 0 1 p [] [.i64]] x lim := by
  intro α host st fuel L a v ws limit ct av start
  cases fuel with
  | zero => simp [Follows, exec, execOne.eq_def]
  | succ f =>
    apply Follows.single
    apply block
    refine (inner (fuel := f) (Depth.down limit (Nat.le_succ _)) ct av start).bind ?_
    rintro out d z ⟨us, result, atD⟩
    refine .done ⟨us, result.leave_one, ?_⟩
    cases result with
    | @branch _ j h => cases j <;> exact atD
    | _ => exact atD

#print axioms Settles.scope
#print axioms Delivers.scope

end LeanExe.X86.Native.Control
