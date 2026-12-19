module

public import DirectX86.RefCertificate

/-! Initialization and the enclosing block of the record scan. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def counted (p : Wasm.Program) : Wasm.Program :=
  [.constI64 0, .localSet 9, .block 0 0 [stmt p]]

def recordArm (m : Wasm.Module) : Option Wasm.Program := do
  let f ← m.funcs[1]?
  let .block _ _ [.loop _ _ outer _ _] _ _ ← f.body.getLast? | none
  let .iff _ _ children _ _ _ ← outer[21]? | none
  let .iff 0 0 record [] [] [] ← children[15]? | none
  return record

def initBytes := pushLiteral 0 13 ++ pushLocal 13 9

variable {α : Type} {s t : Snapshot α} {m : Wasm.Module}

def Snapshot.reset (s : Snapshot α) : Snapshot α :=
  {s with ls := s.ls.set 8 (.i64 0), ws := put (put s.ws 13 0) 9 0}

structure Sized (s : Snapshot α) : Prop where
  params : s.ps.length = 1
  locals : s.ls.length = 12
  width : s.ls[5]? = some (.i64 (s.ws 6))

theorem Sized.reset (h : Sized s) : Indexed s.reset := by
  refine ⟨h.params, by simp [Snapshot.reset, h.locals], ?_, ?_⟩
  · change (s.ls.set 8 (.i64 0))[8]? = some (.i64 0)
    simp [h.locals]
  · change (s.ls.set 8 _)[5]? = some (.i64 (s.ws 6))
    simpa [List.getElem?_set] using h.width

theorem reset_code (s : Snapshot α) {n : Nat} (room : 16 ≤ n) :
    Interval n s.ws s.reset.ws initBytes 4 := by
  have a : Interval n s.ws (put s.ws 13 0) (pushLiteral 0 13) 2 :=
    Interval.fill (arg := .literal 0) trivial (by omega) (by decide +kernel) rfl
  exact a.append (Interval.fill (arg := .localWord 13) (i := 9) (show 13 < n by omega)
    (by omega) (by decide +kernel) rfl)

theorem block_break {fuel : Nat} {env : Wasm.HostEnv α} {i : Wasm.Instruction}
    (rest : Wasm.Program) (exec : Wasm.execOne fuel m s.st s.frame i env =
      .Break 0 t.st t.frame) :
    Wasm.exec (fuel+1) m s.st s.frame (.block 0 0 [i] :: rest) env =
      Wasm.exec (fuel+1) m t.st t.frame rest env := by
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [Wasm.exec, exec]
  rfl

theorem reset_source {fuel : Nat} {env : Wasm.HostEnv α} (size : Sized s)
    (rest : Wasm.Program) :
    Wasm.exec (fuel+1) m s.st s.frame (.constI64 0 :: .localSet 9 :: rest) env =
      Wasm.exec (fuel+1) m s.reset.st s.reset.frame rest env := by
  have put9 : (Wasm.Locals.mk s.ps s.ls [.i64 0]).set? 9 (.i64 0) =
      some ⟨s.ps,s.ls.set 8 (.i64 0),[.i64 0]⟩ := by simp [size.params, size.locals]
  simp only [Snapshot.frame, Snapshot.reset, Wasm.exec, Wasm.execOne.eq_def, put9]

theorem counted_source {fuel : Nat} {env : Wasm.HostEnv α} {p : Wasm.Program}
    (size : Sized s) (rest : Wasm.Program)
    (exec : Wasm.execOne (fuel+2) m s.reset.st s.reset.frame (stmt p) env =
      .Break 0 t.st t.frame) :
    Wasm.exec (fuel+3) m s.st s.frame (counted p ++ rest) env =
      Wasm.exec (fuel+3) m t.st t.frame rest env := by
  exact (reset_source size _).trans (block_break (s := s.reset) (t := t) rest exec)

theorem History.before {X : Setting} {l : Layout} {base : U64} {v w u : MachineView}
    {k : Nat} (h : History X l base s w k u) (out : Outside X l.sp l.n v w) :
    History X l base s v k u := by
  induction h with
  | start same => exact .start (out.trans same)
  | step _ eff ih => exact .step ih eff

#print axioms Sized.reset
#print axioms reset_code
#print axioms counted_source
#print axioms History.before

end LeanExe.X86.Loop
