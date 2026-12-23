module

public import DirectX86.LoopPath

/-! Indexed source states and the two loop reductions in Talos.
Use the natural difference for termination even though the loop
increment itself is a 64-bit Wasm addition. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Slot

structure Snapshot (α : Type) where
  st : Wasm.Store α
  ps : List Wasm.Value
  ls : List Wasm.Value
  ws : Words

variable {α : Type}

def Snapshot.frame (s : Snapshot α) : Wasm.Locals := ⟨s.ps, s.ls, []⟩

structure Indexed (s : Snapshot α) : Prop where
  params : s.ps.length = 1
  locals : s.ls.length = 12
  index : s.ls[8]? = some (.i64 (s.ws 9))
  width : s.ls[5]? = some (.i64 (s.ws 6))

def Snapshot.inc (s : Snapshot α) : Snapshot α :=
  {s with ls := s.ls.set 8 (.i64 (s.ws 9 + 1)), ws := (advanced s.ws).words}

theorem Indexed.inc {s : Snapshot α} (h : Indexed s) : Indexed s.inc := by
  refine ⟨h.params, by simp [Snapshot.inc, h.locals], ?_, ?_⟩
  · simp [Snapshot.inc, h.locals, advanced, put]
  · simpa [Snapshot.inc, List.getElem?_set, advanced, put] using h.width

def iteration (p : Wasm.Program) := header ++ (p ++ (advanceProgram ++ [.br 0]))

def stmt (p : Wasm.Program) : Wasm.Instruction := .loop 0 0 (iteration p)

theorem Indexed.head {s : Snapshot α} (h : Indexed s) (m : Wasm.Module)
    (env : Wasm.HostEnv α) (p : Wasm.Program) (fuel : Nat) :
    Wasm.exec (fuel+1) m s.st s.frame (iteration p) env =
      if s.ws 9 < s.ws 6 then Wasm.exec (fuel+1) m s.st s.frame
        (p ++ (advanceProgram ++ [.br 0])) env else .Break 1 s.st s.frame := by
  have idx : s.frame.get 9 = some (.i64 (s.ws 9)) := by
    simpa [Snapshot.frame, h.params, h.locals] using h.index
  have bound : s.frame.get 6 = some (.i64 (s.ws 6)) := by
    simpa [Snapshot.frame, h.params, h.locals] using h.width
  rw [iteration, header_source m fuel s.st env s.frame s.ws _ idx bound]
  by_cases lt : s.ws 9 < s.ws 6
  · rw [ge, ite_eq_right (show ¬s.ws 9 ≥ s.ws 6 from Nat.not_le.mpr lt), ite_eq_left rfl,
      ite_eq_left lt]
  · rw [ge, ite_eq_left (show s.ws 9 ≥ s.ws 6 from Nat.le_of_not_lt lt),
      ite_eq_right (by decide), ite_eq_right lt]

theorem leave {s : Snapshot α} {m : Wasm.Module} {env : Wasm.HostEnv α} {p : Wasm.Program}
    {fuel : Nat} (h : Wasm.exec fuel m s.st s.frame (iteration p) env = .Break 1 s.st s.frame) :
    Wasm.execOne (fuel+1) m s.st s.frame (stmt p) env = .Break 0 s.st s.frame := by
  unfold stmt
  rw [Wasm.execOne.eq_def]
  simp only [h]

theorem restart {s t : Snapshot α} {m : Wasm.Module} {env : Wasm.HostEnv α} {p : Wasm.Program}
    {fuel : Nat} (h : Wasm.exec fuel m s.st s.frame (iteration p) env = .Break 0 t.st t.frame) :
    Wasm.execOne (fuel+1) m s.st s.frame (stmt p) env =
      Wasm.execOne fuel m t.st t.frame (stmt p) env := by
  unfold stmt
  rw [Wasm.execOne.eq_def]
  simp only [h]
  rfl

#print axioms Indexed.inc
#print axioms Indexed.head
#print axioms leave
#print axioms restart

end LeanExe.X86.Loop
