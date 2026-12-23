module

public import DirectX86.ControlGuarded

/-! Test the condition at its actual PC. A true condition executes the
unconditional jump, while a false condition lands at the remainder. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {pos entry arity k n off check last : Nat}
    {body : List UInt8} {g p x y : Program}

theorem Motion.guarded {pred : Condition} {lim : Depth}
    (guardRun : Motion m im e pos entry arity k n body off check pred.height g x lim)
    (room : k+pred.lastSlot < n)
    (cmp : pred.check (Copy.window arity body k) check k = true)
    (test : testOK (Copy.window arity body k) (check+pred.size) k (check+pred.size+21) = true)
    (exit : jmpOK (Copy.window arity body k) (check+pred.size+16) last = true)
    (runs : Motion m im e pos entry arity k n body (check+pred.size+21) last 0 p y lim) :
    Motion m im e pos entry arity k n body off last 0 (Control.guarded g p pred) (x ++ y) lim := by
  intro α host st fuel L a v ws limit ct av start
  obtain ⟨left, right⟩ := Available.split av
  apply Follows.single
  cases fuel with
  | zero => rw [execOne.eq_def]; exact fun h => False.elim (h rfl)
  | succ d =>
    apply block
    cases d with
    | zero =>
      cases g <;> simp only [List.nil_append, List.cons_append] <;> simp only [exec, execOne.eq_def] <;>
        exact fun h => False.elim (h rfl)
    | succ f =>
      have bound := Depth.down limit (Nat.le_succ _)
      refine guardRun.then_run bound ct left start ?_
      intro gs c z atC
      refine compare cmp room atC.here ?_
      intro b w atB
      let js := pred.changed gs k
      let flag := pred.test (gs k) (gs (k+1))
      have flagEq : js k = flag.toUInt64 := by simp [js, flag, Condition.changed, put]
      have restored : arguments k js = arguments k gs := Linear.arguments_keep (Nat.le_refl _)
      intro ends
      refine .more (branch atB.1 (by omega : k < n) flagEq test) ?_
      rintro r j ⟨atR, keeps, rfl⟩
      have old := move ct atC atB
      by_cases zero : flag = 0
      · rw [ite_eq_left zero] at atR
        have step : exec (f+1) m st ⟨arguments k gs, [], [.i32 flag]⟩
            (.br_if 0 :: p) host = exec (f+1) m st (frame k 0 js) p host := by
          simp only [exec, execOne.eq_def, zero, frame, Linear.values, restored]
        rw [step] at ends ⊢
        refine (runs bound ct right (move ct old ⟨atR, keeps, .refl⟩) ends).bind ?_
        intro d u post
        generalize exec (f+1) m st (frame k 0 js) p host = out at post ⊢
        cases out with
        | Fallthrough =>
          obtain ⟨rfl, vs, rfl, atD⟩ := post
          exact .done ⟨rfl, vs, rfl, atD⟩
        | _ => exact False.elim post
      · rw [ite_eq_right zero] at atR
        refine .more (jump atR exit) ?_
        rintro l q ⟨land, regs, rfl⟩
        have step : exec (f+1) m st ⟨arguments k gs, [], [.i32 flag]⟩
            (.br_if 0 :: p) host = .Break 0 st (frame k 0 js) := by
          simp only [exec, execOne.eq_def, frame, Linear.values, restored]
        rw [step]
        exact .done ⟨rfl, js, rfl, move ct old
          ⟨land, fun g h j => by rw [regs]; exact keeps g h j, .refl⟩⟩

#print axioms Motion.guarded

end LeanExe.X86.Native.Control
