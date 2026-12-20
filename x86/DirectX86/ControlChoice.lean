module

public import DirectX86.ControlSteps

/-! If/else with two independently checked paths. The taken path skips
the alternate using the installed displacement. Both paths rejoin with
the stack balanced and with the parameters of the selected arm. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

def choice (g yes no : Program) (pred : Condition := .binary .uge)
    (rs : List ValueType := []) : Program :=
  g ++ [pred.op, .iff 0 rs.length yes no [] rs]

theorem choice_ok {pred : Condition} {text : List Byte} {k n off mid stop : Nat}
    {g yes no : Program} {gc : Linear.Effect}
    (guardCheck : Linear.analyze k n 0 g = some gc) (hg : gc.height = pred.height)
    (room : k+pred.lastSlot < n) (sg : sliceOK text off gc.code = true)
    (cmp : pred.check text (off+gc.code.length) k = true)
    (test : testOK text (off+gc.code.length+pred.size) k (mid+5) = true)
    (left : RunsTo text k n (off+gc.code.length+pred.size+16) mid yes)
    (skip : jmpOK text mid stop = true)
    (right : RunsTo text k n (mid+5) stop no) :
    RunsTo text k n off stop (choice g yes no pred) := by
  intro α X base sp a v ws m host st fuel start
  refine span guardCheck sg start ?_
  intro gs c z atC
  rw [hg]
  refine compare cmp room atC.1 ?_
  intro e y atE
  let js := pred.changed gs k
  let flag := pred.test (gs k) (gs (k+1))
  have flagEq : js k = flag.toUInt64 := by simp [js, flag, Condition.changed, put]
  have restored : arguments k js = arguments k gs := Linear.arguments_keep (Nat.le_refl _)
  apply Follows.single
  refine conditional (x := flag) (vs := []) rfl ?_
  refine .more (branch atE.1 (by omega : k < n) flagEq test) ?_
  rintro r j ⟨atR, keeps, rfl⟩
  have old := atC.trans atE
  have kept := old.2.1.trans keeps
  apply Path.done
  apply block
  change Follows X (exec fuel m st (frame k 0 gs) (if flag ≠ 0 then yes else no) host)
    (Finished (Ready X base text sp n k stop st a v) ∘ leave 0 []) r j
  have restore : frame k 0 gs = frame k 0 js := by simp [frame, Linear.values, restored]
  rw [restore]
  by_cases zero : flag = 0
  · rw [ite_eq_left zero] at atR
    rw [ite_eq_right (not_not.mpr zero)]
    refine (right.anyFuel atR).bind ?_
    intro out b w post
    cases out with
    | Fallthrough =>
      obtain ⟨rfl, us, rfl, atB⟩ := post
      exact .done ⟨rfl, us, rfl, atB.1, kept.trans atB.2.1, old.2.2.trans atB.2.2⟩
    | _ => exact False.elim post
  · rw [ite_eq_right zero] at atR
    rw [ite_eq_left zero]
    refine (left.anyFuel atR).bind ?_
    intro out b w post
    cases out with
    | Fallthrough =>
      obtain ⟨rfl, us, rfl, atB⟩ := post
      refine .more (jump atB.1 skip) ?_
      rintro l q ⟨land, regs, rfl⟩
      have stable : Keeps a l := by
        intro reg hr hc
        rw [regs]
        exact (kept.trans atB.2.1) reg hr hc
      exact .done ⟨rfl, us, rfl, land, stable, old.2.2.trans atB.2.2⟩
    | _ => exact False.elim post

#print axioms choice_ok

end LeanExe.X86.Native.Control
