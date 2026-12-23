module

public import DirectX86.ControlSteps

/-! Check a native loop, including the entire guard and update programs.
Either program may modify any parameter. The guard leaves two words to
compare and the update runs with an empty operand stack. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control

open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

def cycleBody (g p : Program) (pred : Condition := .binary .uge) : Program :=
  g ++ (pred.op :: .br_if 1 :: (p ++ [.br 0]))

def cycle (g p : Program) (pred : Condition := .binary .uge) : Instruction :=
  .loop 0 0 (cycleBody g p pred) [] []

def whileLT (g p : Program) (pred : Condition := .binary .uge) : Instruction :=
  .block 0 0 [cycle g p pred] [] []

def checkWhile (text : List Byte) (k n off stop : Nat) (g p : Program) : Bool :=
  match Linear.analyze k n 0 g, Linear.analyze k n 0 p with
  | some guardCode, some bodyCode =>
    let cmp := off + guardCode.code.length
    let cond := cmp + 33
    let body := cond + 21
    guardCode.height == 2 && bodyCode.height == 0 && k+1 < n &&
    sliceOK text off guardCode.code && compareOK text cmp k &&
    testOK text cond k body && jmpOK text (cond+16) stop &&
    sliceOK text body bodyCode.code && jmpOK text (body+bodyCode.code.length) off &&
    body + bodyCode.code.length + 5 == stop
  | _, _ => false

variable {α : Type} {X : Setting} {base n off k stop fuel : Nat} {sp : U64}
  {text : List Byte} {a : IntRegs} {v : MachineView} {ws : Words}
  {m : Module} {host : HostEnv α} {st : Store α} {g p : Program}

theorem loop_core {pred : Condition} {gc : Linear.Effect} {last : Nat}
    (guardCheck : Linear.analyze k n 0 g = some gc) (hg : gc.height = pred.height)
    (room : k+pred.lastSlot < n) (sg : sliceOK text off gc.code = true)
    (cmp : pred.check text (off+gc.code.length) k = true)
    (test : testOK text (off+gc.code.length+pred.size) k (off+gc.code.length+pred.size+21) = true)
    (exit : jmpOK text (off+gc.code.length+pred.size+16) stop = true)
    (runs : RunsTo text k n (off+gc.code.length+pred.size+21) last p)
    (restart : jmpOK text last off = true)
    (start : At X base text sp n ws off a v) :
    Follows X (execOne fuel m st (frame k 0 ws) (whileLT g p pred) host)
      (Finished (Ready X base text sp n k stop st a v)) a v := by
  cases fuel with
  | zero => rw [execOne.eq_def]; exact fun h => False.elim (h rfl)
  | succ d =>
    unfold whileLT
    apply block
    apply Follows.single
    let inv := Ready X base text sp n k off st a v
    have initial : inv st (frame k 0 ws) a v :=
      ⟨rfl, ws, rfl, start, fun _ _ _ => rfl, .refl⟩
    apply loop initial
    rintro f _ t u b w ⟨rfl, us, rfl, atB⟩
    cases f with
    | zero =>
      unfold cycleBody
      cases g <;> simp only [List.nil_append, List.cons_append] <;> simp only [exec, execOne.eq_def] <;>
        exact fun h => False.elim (h rfl)
    | succ f =>
      refine span guardCheck sg atB.1 ?_
      intro gs c z atC
      rw [hg]
      refine compare cmp room atC.1 ?_
      intro e y atE
      let js := pred.changed gs k
      let flag := pred.test (gs k) (gs (k+1))
      have flagEq : js k = flag.toUInt64 := by simp [js, flag, Condition.changed, put]
      have restored : arguments k js = arguments k gs := Linear.arguments_keep (Nat.le_refl _)
      intro ends
      refine .more (branch atE.1 (by omega : k < n) flagEq test) ?_
      rintro r j ⟨atR, keeps, rfl⟩
      have old := (atB.trans atC).trans atE
      have kept := old.2.1.trans keeps
      by_cases zero : flag = 0
      · rw [ite_eq_left zero] at atR
        have step : exec (f+1) m t ⟨arguments k gs, [], [.i32 flag]⟩
            (.br_if 1 :: (p ++ [.br 0])) host =
            exec (f+1) m t (frame k 0 js) (p ++ [.br 0]) host := by
          simp only [exec, execOne.eq_def, zero, frame, Linear.values, restored]
        rw [step] at ends ⊢
        refine runs.then_run atR ?_ ends
        intro bs d u atD _
        rw [exec, execOne.eq_def]
        refine .more (jump atD.1 restart) ?_
        rintro l q ⟨land, regs, rfl⟩
        have stable : Keeps a l := by
          intro reg hr hc
          rw [regs]
          exact (kept.trans atD.2.1) reg hr hc
        exact .done ⟨rfl, bs, rfl, land, stable, old.2.2.trans atD.2.2⟩
      · rw [ite_eq_right zero] at atR
        refine .more (jump atR exit) ?_
        rintro l q ⟨land, regs, rfl⟩
        have step : exec (f+1) m t ⟨arguments k gs, [], [.i32 flag]⟩
            (.br_if 1 :: (p ++ [.br 0])) host =
            .Break 1 t (frame k 0 js) := by
          simp only [exec, execOne.eq_def, frame, Linear.values, restored]
        rw [step]
        exact .done ⟨rfl, js, rfl, land, fun g h j => by rw [regs]; exact kept g h j, old.2.2⟩

theorem while_ok (ok : checkWhile text k n off stop g p = true)
    (start : At X base text sp n ws off a v) :
    Follows X (execOne fuel m st (frame k 0 ws) (whileLT g p) host)
      (Finished (Ready X base text sp n k stop st a v)) a v := by
  unfold checkWhile at ok
  split at ok <;> try contradiction
  rename_i gc bc guardCheck bodyCheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hb⟩, room⟩, sg⟩, cmp⟩, test⟩, exit⟩, sb⟩, restart⟩, _⟩ := ok
  exact loop_core (pred := .binary .uge) guardCheck hg room sg cmp test exit
    (RunsTo.linear bodyCheck hb sb) restart start

#print axioms loop_core
#print axioms while_ok

end LeanExe.X86.Native.Control
