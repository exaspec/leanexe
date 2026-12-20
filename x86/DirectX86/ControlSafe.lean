module

public import DirectX86.ControlShape

/-! Exact stack behavior of structured regions on every non-exhausted
source run. A loop may restart with new parameters and strictly less fuel. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {lim : Depth} {k : Nat} {g yes no p : Program}
    {α : Type} {st : Store α} {host : HostEnv α} {ws : Words} {fuel : Nat}

variable {pred : Condition}

theorem values_take {h : Nat} : (Linear.values k ws h).take h = Linear.values k ws h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [Linear.values, ih]

theorem Safe.branch {rs : List ValueType} (guardCode : Safe m k pred.height g lim)
    (left : Safe m k rs.length yes lim) (right : Safe m k rs.length no lim) : Safe m k rs.length (choice g yes no pred rs) lim := by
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
    have checked : Safe m k rs.length arm lim := by unfold arm; split <;> assumption
    simp only [exec, execOne.eq_def] at ends ⊢
    have done : exec fuel m st (frame k 0 us) arm host ≠ .OutOfFuel := by
      intro bad
      change exec fuel m st ⟨arguments k us, [], []⟩
        (if flag ≠ 0 then yes else no) host = .OutOfFuel at bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨vs, final⟩ := checked (Depth.down bound (Nat.le_succ _)) done
    change exec fuel m st ⟨arguments k us, [], []⟩ (if flag ≠ 0 then yes else no) host = _ at final
    refine ⟨vs, ?_⟩
    rw [final]
    simp [frame, values_take]

private theorem cycleStep (guardCode : Safe m k pred.height g lim) (update : Safe m k 0 p lim)
    (bound : lim.allows fuel) (ends : exec fuel m st (frame k 0 ws) (cycleBody g p pred) host ≠ .OutOfFuel) :
    ∃ vs, exec fuel m st (frame k 0 ws) (cycleBody g p pred) host = .Break 1 st (frame k 0 vs) ∨
      exec fuel m st (frame k 0 ws) (cycleBody g p pred) host = .Break 0 st (frame k 0 vs) := by
  cases fuel with
  | zero =>
    unfold cycleBody at ends
    cases g <;> simp [exec, execOne.eq_def] at ends
  | succ f =>
    rw [cycleBody, exec_append] at ends ⊢
    have ok : exec (f+1) m st (frame k 0 ws) g host ≠ .OutOfFuel := by
      intro eq
      rw [eq] at ends
      exact ends rfl
    obtain ⟨us, eq⟩ := guardCode bound ok
    simp only [eq, compareExec] at ends ⊢
    by_cases zero : pred.test (us k) (us (k+1)) = 0
    · have skip : exec (f+1) m st ⟨arguments k us, [], [.i32 (pred.test (us k) (us (k+1)))]⟩
          (.br_if 1 :: (p ++ [.br 0])) host = exec (f+1) m st (frame k 0 us) (p ++ [.br 0]) host := by
        rw [exec, execOne.eq_def]
        simp only [zero]
        rfl
      rw [skip, exec_append] at ends ⊢
      have next : exec (f+1) m st (frame k 0 us) p host ≠ .OutOfFuel := by
        intro bad
        rw [bad] at ends
        exact ends rfl
      obtain ⟨vs, step⟩ := update bound next
      refine ⟨vs, .inr ?_⟩
      rw [step]
      simp only [exec, execOne.eq_def]
    · refine ⟨us, .inl ?_⟩
      rw [exec, execOne.eq_def]
      simp [frame, Linear.values]

private theorem cycleSafe (guardCode : Safe m k pred.height g lim) (update : Safe m k 0 p lim)
    (bound : lim.allows fuel) (ends : execOne fuel m st (frame k 0 ws) (cycle g p pred) host ≠ .OutOfFuel) :
    ∃ vs, execOne fuel m st (frame k 0 ws) (cycle g p pred) host = .Break 0 st (frame k 0 vs) := by
  induction fuel generalizing ws with
  | zero => simp [execOne.eq_def] at ends
  | succ fuel ih =>
    rw [cycle, execOne_loop_succ] at ends ⊢
    have ok : exec fuel m st (frame k 0 ws) (cycleBody g p pred) host ≠ .OutOfFuel := by
      intro eq
      rw [eq] at ends
      exact ends rfl
    obtain ⟨vs, stop | step⟩ := cycleStep guardCode update (Depth.down bound (Nat.le_succ _)) ok
    · refine ⟨vs, ?_⟩
      rw [stop]
    · rw [step] at ends ⊢
      exact ih (ws := vs) (Depth.down bound (Nat.le_succ _)) ends

theorem Safe.iterate (guardCode : Safe m k pred.height g lim) (update : Safe m k 0 p lim) :
    Safe m k 0 [whileLT g p pred] lim := by
  intro α host st fuel ws bound ends
  cases fuel with
  | zero => simp [exec, execOne.eq_def] at ends
  | succ fuel =>
    rw [whileLT, exec_block_cons, exec] at ends ⊢
    have ok : execOne fuel m st (frame k 0 ws) (cycle g p pred) host ≠ .OutOfFuel := by
      intro eq
      rw [eq] at ends
      exact ends rfl
    obtain ⟨vs, eq⟩ := cycleSafe guardCode update (Depth.down bound (Nat.le_succ _)) ok
    refine ⟨vs, ?_⟩
    rw [eq]
    simp [exec, frame, Linear.values]

#print axioms Safe.branch
#print axioms Safe.iterate

end LeanExe.X86.Native.Control
