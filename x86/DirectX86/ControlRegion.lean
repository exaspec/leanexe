module

public import DirectX86.ControlWhile
public import DirectX86.ControlChoice

/-! Compose checked regions inside the same native frame. In particular,
sequential loops may take unrelated, input-dependent numbers of trips. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {α : Type} {X : Setting} {base n off k stop mid fuel : Nat} {sp : U64}
  {text : List Byte} {a : IntRegs} {v : MachineView} {ws : Words}
  {m : Module} {host : HostEnv α} {st : Store α} {p q : Program} {Q : Post α}

inductive Region where
  | plain (p : Program)
  | iterate (guardCode : Program) (update : Region)
  | branch (guardCode : Program) (yes no : Region)
  | seq (left right : Region)

def Region.loop (g p : Program) : Region := .iterate g (.plain p)

def Region.program : Region → Program
  | .plain p => p
  | .iterate g p => [whileLT g p.program]
  | .branch g yes no => choice g yes.program no.program
  | .seq left right => left.program ++ right.program

def Region.check (text : List Byte) (k n : Nat) : Region → Nat → Option Nat
  | .plain p, pos => do
    let e ← Linear.analyze k n 0 p
    if e.height = 0 ∧ sliceOK text pos e.code then return pos+e.code.length else none
  | .iterate g p, pos => do
    let x ← Linear.analyze k n 0 g
    let cmp := pos + x.code.length
    let cond := cmp + 33
    let last ← p.check text k n (cond+21)
    if x.height = 2 ∧ k+1 < n ∧ sliceOK text pos x.code ∧ compareOK text cmp k ∧
        testOK text cond k (cond+21) ∧ jmpOK text (cond+16) (last+5) ∧ jmpOK text last pos
    then return last+5 else none
  | .branch g yes no, pos => do
    let x ← Linear.analyze k n 0 g
    let cmp := pos + x.code.length
    let cond := cmp + 33
    let last ← yes.check text k n (cond+16)
    let dst ← no.check text k n (last+5)
    if x.height = 2 ∧ k+1 < n ∧ sliceOK text pos x.code ∧ compareOK text cmp k ∧
        testOK text cond k (last+5) ∧ jmpOK text last dst then return dst else none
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
    exact RunsTo.linear run shape.1 shape.2
  | iterate g p ih =>
    rw [check] at ok
    obtain ⟨x, guardCheck, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨last, body, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i checked
    cases ok
    obtain ⟨hg, room, sg, cmp, test, exit, restart⟩ := checked
    intro α X base sp a v ws m host st fuel start
    exact (loop_core guardCheck hg room sg cmp test exit (ih body) restart start).single
  | branch g yes no ih jh =>
    rw [check] at ok
    obtain ⟨x, guardCheck, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨last, lhs, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨dst, rhs, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i checked
    cases ok
    obtain ⟨hg, room, sg, cmp, test, skip⟩ := checked
    exact choice_ok guardCheck hg room sg cmp test (ih lhs) skip (jh rhs)
  | seq left right ih jh =>
    rw [check] at ok
    obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp ok
    exact RunsTo.append (ih first) (jh last)

#print axioms Region.check_ok

end LeanExe.X86.Native.Control
