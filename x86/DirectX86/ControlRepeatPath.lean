module

public import DirectX86.ControlRepeat

/-! Establish the loop-head invariant before executing the prefix and
on the taken edge. The untaken edge lands immediately after the jump. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {pos entry arity k n off check : Nat}
    {body : List UInt8} {p x : Program}

theorem Motion.repeatWhile {pred : Condition} {lim : Depth}
    (run : Motion m im e pos entry arity k n body off check pred.height p x lim)
    (room : k+pred.lastSlot < n)
    (cmp : pred.check (Copy.window arity body k) check k = true)
    (test : testOK (Copy.window arity body k) (check+pred.size) k (check+pred.size+21) = true)
    (restart : jmpOK (Copy.window arity body k) (check+pred.size+16) off = true) :
    Motion m im e pos entry arity k n body off (check+pred.size+21) 0 [postLoop p pred] x lim := by
  intro α host st fuel L a v ws limit ct av start
  apply Follows.single
  let inv := L.ready entry arity k n body 0 off st
  have initial : inv st (frame k 0 ws) a v := ⟨rfl, ws, rfl, start⟩
  apply loop initial
  rintro f less t u b w ⟨rfl, us, rfl, atB⟩
  cases f with
  | zero =>
    cases p <;> simp only [List.nil_append, List.cons_append] <;> simp only [exec, execOne.eq_def] <;>
      exact fun h => False.elim (h rfl)
  | succ f =>
    refine run.then_run (Depth.down limit (Nat.le_of_lt less)) ct av atB ?_
    intro gs c z atC
    refine compare cmp room atC.here ?_
    intro d y atD
    let js := pred.changed gs k
    let flag := pred.test (gs k) (gs (k+1))
    have flagEq : js k = flag.toUInt64 := by simp [js, flag, Condition.changed, put]
    have restored : arguments k js = arguments k gs := Linear.arguments_keep (Nat.le_refl _)
    intro _
    refine .more (branch atD.1 (by omega : k < n) flagEq test) ?_
    rintro r j ⟨atR, keeps, rfl⟩
    have old := move ct atC atD
    by_cases zero : flag = 0
    · rw [ite_eq_left zero] at atR
      have step : exec (f+1) m t ⟨arguments k gs, [], [.i32 flag]⟩ [.br_if 0] host =
          .Fallthrough t (frame k 0 js) := by
        simp only [exec, execOne.eq_def, zero, frame, Linear.values, restored]
      rw [step]
      exact .done ⟨rfl, js, rfl, move ct old ⟨atR, keeps, .refl⟩⟩
    · rw [ite_eq_right zero] at atR
      refine .more (jump atR restart) ?_
      rintro l q ⟨land, regs, rfl⟩
      have step : exec (f+1) m t ⟨arguments k gs, [], [.i32 flag]⟩ [.br_if 0] host =
          .Break 0 t (frame k 0 js) := by
        simp only [exec, execOne.eq_def, frame, Linear.values, restored]
      rw [step]
      exact .done ⟨rfl, js, rfl, move ct old
        ⟨land, fun g h j => by rw [regs]; exact keeps g h j, .refl⟩⟩

#print axioms Motion.repeatWhile

end LeanExe.X86.Native.Control
