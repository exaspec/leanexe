module

public import DirectX86.ControlWhile

/-! Compose checked regions inside the same native frame. In particular,
sequential loops may take unrelated, input-dependent numbers of trips. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {α : Type} {X : Setting} {base n off k stop mid fuel : Nat} {sp : U64}
  {text : List Byte} {a : IntRegs} {v : MachineView} {ws : Words}
  {m : Module} {host : HostEnv α} {st : Store α} {p q : Program} {Q : Post α}

def RunsTo (text : List Byte) (k n off stop : Nat) (p : Program) : Prop :=
  ∀ {α : Type} {X : Setting} {base : Nat} {sp : U64} {a : IntRegs} {v : MachineView}
    {ws : Words} {m : Module} {host : HostEnv α} {st : Store α} {fuel : Nat},
    At X base text sp n ws off a v →
    Follows X (exec (fuel+1) m st (frame k 0 ws) p host)
      (Finished (Ready X base text sp n k stop st a v)) a v

theorem RunsTo.then_run (h : RunsTo text k n off mid p)
    (start : At X base text sp n ws off a v)
    (next : ∀ us b w, Arrived X base text sp n us mid a v b w →
      Follows X (exec (fuel+1) m st (frame k 0 us) q host) Q b w) :
    Follows X (exec (fuel+1) m st (frame k 0 ws) (p ++ q) host) Q a v := by
  refine Follows.append (next := Ready X base text sp n k mid st a v) ?_ ?_
  · refine (h start).bind ?_
    intro c b w post
    cases c with
    | Fallthrough => exact .done post
    | _ => exact False.elim post
  · rintro _ _ b w ⟨rfl, us, rfl, arrived⟩
    exact next us b w arrived

theorem RunsTo.append (h : RunsTo text k n off mid p) (j : RunsTo text k n mid stop q) :
    RunsTo text k n off stop (p ++ q) := by
  intro α X base sp a v ws m host st fuel start
  refine h.then_run start ?_
  intro us b w atB
  refine (j atB.1).bind ?_
  intro c d z post
  cases c with
  | Fallthrough =>
    obtain ⟨eq, vs, shape, endState⟩ := post
    exact .done ⟨eq, vs, shape, atB.trans endState⟩
  | _ => exact False.elim post

inductive Region where
  | plain (p : Program)
  | loop (guardCode update : Program)
  | seq (left right : Region)

def Region.program : Region → Program
  | .plain p => p
  | .loop g p => [whileLT g p]
  | .seq left right => left.program ++ right.program

def Region.check (text : List Byte) (k n : Nat) : Region → Nat → Option Nat
  | .plain p, pos => do
    let e ← Linear.analyze k n 0 p
    if e.height = 0 ∧ sliceOK text pos e.code then return pos+e.code.length else none
  | .loop g p, pos => do
    let x ← Linear.analyze k n 0 g
    let y ← Linear.analyze k n 0 p
    let dst := pos + x.code.length + 33 + 21 + y.code.length + 5
    if checkWhile text k n pos dst g p then return dst else none
  | .seq left right, pos => do
    right.check text k n (← left.check text k n pos)

theorem Region.check_ok {r : Region} (ok : r.check text k n off = some stop) :
    RunsTo text k n off stop r.program := by
  induction r generalizing off stop with
  | plain p =>
    rw [check] at ok
    obtain ⟨e, run, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i shape
    cases ok
    intro α X base sp a v ws m host st fuel start
    rw [program, ← List.append_nil p]
    refine span run shape.2 start ?_
    intro us b w arrived
    rw [shape.1, exec]
    exact fun _ => .done ⟨rfl, us, rfl, arrived⟩
  | loop g p =>
    rw [check] at ok
    obtain ⟨x, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i checked
    cases ok
    intro α X base sp a v ws m host st fuel start
    exact (while_ok checked start).single
  | seq left right ih jh =>
    rw [check] at ok
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    exact RunsTo.append (ih first) (jh last)

#print axioms RunsTo.then_run
#print axioms RunsTo.append
#print axioms Region.check_ok

end LeanExe.X86.Native.Control
