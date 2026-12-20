module

public import DirectX86.ControlMotion

/-! Prove an arbitrary number of loop iterations with real CALL, RET
and status branches in both the comparison operands and the update. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {pos entry arity k n off check last stop : Nat}
    {body : List UInt8} {g p x y : Program}

theorem Motion.iterate {pred : Condition} {lim : Depth}
    (guardRun : Motion m im e pos entry arity k n body off check pred.height g x lim)
    (room : k+pred.lastSlot < n)
    (cmp : pred.check (Copy.window arity body k) check k = true)
    (test : testOK (Copy.window arity body k) (check+pred.size) k (check+pred.size+21) = true)
    (exit : jmpOK (Copy.window arity body k) (check+pred.size+16) stop = true)
    (runs : Motion m im e pos entry arity k n body (check+pred.size+21) last 0 p y lim)
    (restart : jmpOK (Copy.window arity body k) last off = true) :
    Motion m im e pos entry arity k n body off stop 0 [whileLT g p pred] (x ++ y) lim := by
  intro α host st fuel L a v ws limit ct av start
  obtain ⟨left, right⟩ := Available.split av
  apply Follows.single
  cases fuel with
  | zero => rw [execOne.eq_def]; exact fun h => False.elim (h rfl)
  | succ d =>
    unfold whileLT
    apply block
    apply Follows.single
    let inv := L.ready entry arity k n body 0 off st
    have initial : inv st (frame k 0 ws) a v :=
      ⟨rfl, ws, rfl, start⟩
    apply loop initial
    rintro f less t u b w ⟨rfl, us, rfl, atB⟩
    cases f with
    | zero =>
      unfold cycleBody
      cases g <;> simp only [List.nil_append, List.cons_append] <;> simp only [exec, execOne.eq_def] <;>
        exact fun h => False.elim (h rfl)
    | succ f =>
      have bound := Depth.down limit (Nat.le_of_lt (Nat.lt_succ_of_lt less))
      refine guardRun.then_run bound ct left atB ?_
      intro gs c z atC
      refine compare cmp room atC.here ?_
      intro e y atE
      let js := pred.changed gs k
      let flag := pred.test (gs k) (gs (k+1))
      have flagEq : js k = flag.toUInt64 := by simp [js, flag, Condition.changed, put]
      have restored : arguments k js = arguments k gs := Linear.arguments_keep (Nat.le_refl _)
      intro ends
      refine .more (branch atE.1 (by omega : k < n) flagEq test) ?_
      rintro r j ⟨atR, keeps, rfl⟩
      have old := move ct atC atE
      by_cases zero : flag = 0
      · rw [ite_eq_left zero] at atR
        have step : exec (f+1) m t ⟨arguments k gs, [], [.i32 flag]⟩
            (.br_if 1 :: (p ++ [.br 0])) host =
            exec (f+1) m t (frame k 0 js) (p ++ [.br 0]) host := by
          simp only [exec, execOne.eq_def, zero, frame, Linear.values, restored]
        rw [step] at ends ⊢
        refine runs.then_run bound ct right (move ct old ⟨atR, keeps, .refl⟩) ?_ ends
        intro bs d u atD _
        rw [exec, execOne.eq_def]
        refine .more (jump atD.here restart) ?_
        rintro l q ⟨land, regs, rfl⟩
        exact .done ⟨rfl, bs, rfl, move ct atD ⟨land, fun _ _ _ => by rw [regs], .refl⟩⟩
      · rw [ite_eq_right zero] at atR
        refine .more (jump atR exit) ?_
        rintro l q ⟨land, regs, rfl⟩
        have step : exec (f+1) m t ⟨arguments k gs, [], [.i32 flag]⟩
            (.br_if 1 :: (p ++ [.br 0])) host =
            .Break 1 t (frame k 0 js) := by
          simp only [exec, execOne.eq_def, frame, Linear.values, restored]
        rw [step]
        exact .done ⟨rfl, js, rfl, move ct old
          ⟨land, fun g h j => by rw [regs]; exact keeps g h j, .refl⟩⟩

#print axioms Motion.iterate

end LeanExe.X86.Native.Control
