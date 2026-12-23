module

public import DirectX86.ControlCond
public import DirectX86.ControlExit

/-! Only normal fallthrough traverses the jump over the other arm.
A return already reached the epilogue and passes through unchanged. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem Settles.branch {depth : Nat} {m : Module} {k : Nat} {g yes no : Program}
    {pred : Condition} {lim : Depth} (guardCode : Safe m k pred.height g lim)
    (left : Settles m k (depth+1) yes lim) (right : Settles m k (depth+1) no lim) : Settles m k depth (choice g yes no pred [.i64]) lim := by
  intro α host st fuel ws bound ends
  cases fuel with
  | zero =>
    unfold choice at ends
    cases g <;> simp [exec, execOne.eq_def] at ends
  | succ fuel =>
    unfold choice at ends ⊢
    rw [exec_append] at ends ⊢
    have ok : exec (fuel+1) m st (frame k 0 ws) g host ≠ .OutOfFuel := by
      intro eq
      rw [eq] at ends
      exact ends rfl
    obtain ⟨us, eq⟩ := guardCode bound ok
    simp only [eq, compareExec] at ends ⊢
    let flag := pred.test (us k) (us (k+1))
    let arm := if flag ≠ 0 then yes else no
    have checked : Settles m k (depth+1) arm lim := by unfold arm; split <;> assumption
    simp only [exec, execOne.eq_def] at ends ⊢
    have done : exec fuel m st (frame k 0 us) arm host ≠ .OutOfFuel := by
      intro bad
      change exec fuel m st ⟨arguments k us, [], []⟩
        (if flag ≠ 0 then yes else no) host = .OutOfFuel at bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨vs, final⟩ := checked (Depth.down bound (Nat.le_succ _)) done
    change Reply k (depth+1) st vs (exec fuel m st ⟨arguments k us, [], []⟩
      (if flag ≠ 0 then yes else no) host) at final
    refine ⟨vs, ?_⟩
    generalize exec fuel m st ⟨arguments k us, [], []⟩
      (if flag ≠ 0 then yes else no) host = out at final ⊢
    cases final with
    | normal => exact .normal
    | ret => exact .ret
    | @branch _ j h =>
      cases j with
      | zero => exact .normal
      | succ j => exact .branch (Nat.le_of_succ_le_succ h)

theorem Delivers.branch {labels : List Nat} {pred : Condition} {lim : Depth} {m : Module} {im : Native.Image} {e : Disk}
    {pos entry arity k n off check mid stop : Nat} {body : List UInt8}
    {g yes no x lhs rhs : Program}
    (guardRun : Motion m im e pos entry arity k n body off check pred.height g x lim)
    (room : k+pred.lastSlot < n)
    (cmp : pred.check (Copy.window arity body k) check k = true)
    (test : testOK (Copy.window arity body k) (check+pred.size) k (mid+5) = true)
    (left : Delivers m im e pos entry arity k n body (check+pred.size+16) mid (stop :: labels) yes lhs lim)
    (skip : jmpOK (Copy.window arity body k) mid stop = true)
    (right : Delivers m im e pos entry arity k n body (mid+5) stop (stop :: labels) no rhs lim) :
    Delivers m im e pos entry arity k n body off stop labels (choice g yes no pred [.i64]) (x ++ (lhs ++ rhs)) lim := by
  intro α host st fuel L a v ws limit ct av start
  obtain ⟨args, arms⟩ := Available.split av
  obtain ⟨yesSpace, noSpace⟩ := Available.split arms
  refine guardRun.choose room cmp test limit ct args start ?_ ?_
  · intro f b w vs bound here
    refine (left bound ct yesSpace here).bind ?_
    rintro out d z ⟨us, result, atD⟩
    cases result with
    | normal =>
      change L.atPC entry arity k n body us mid d z at atD
      refine .more (jump atD.here skip) ?_
      rintro l v ⟨land, regs, rfl⟩
      exact .done ⟨us, .normal, move ct atD ⟨land, fun _ _ _ => by rw [regs], .refl⟩⟩
    | ret => exact .done ⟨us, .ret, atD⟩
    | @branch _ j h =>
      cases j with
      | zero => exact .done ⟨us, .normal, atD⟩
      | succ j => exact .done ⟨us, .branch (Nat.le_of_succ_le_succ h), atD⟩
  · intro f b w vs bound here
    refine (right bound ct noSpace here).bind ?_
    rintro out d z ⟨us, result, atD⟩
    refine .done ⟨us, result.leave_one, ?_⟩
    cases result with
    | @branch _ j h => cases j <;> exact atD
    | _ => exact atD

#print axioms Settles.branch
#print axioms Delivers.branch

end LeanExe.X86.Native.Control
