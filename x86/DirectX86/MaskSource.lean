module

public import DirectX86.MaskRun
public import DirectX86.LoopCertificate

/-! The source-level effect of a clear mask bit is the identity, including
the store and the outer continuation. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Slot

def maskProgram (child : Wasm.Program) : Wasm.Program :=
  [.localGet 7, .localGet 9, .shrUI64, .constI64 1, .andI64, .constI64 0,
    .neI64, .iff 0 0 child []]

variable {α : Type}

theorem Indexed.unmarked {s : Snapshot α} (idx : Indexed s) (m : Wasm.Module)
    (env : Wasm.HostEnv α) (child rest : Wasm.Program) (fuel : Nat)
    (mask : s.ls[6]? = some (.i64 (s.ws 7))) (clear : bit (s.ws 7) (s.ws 9) = 0) :
    Wasm.exec (fuel+1) m s.st s.frame (maskProgram child ++ rest) env =
      Wasm.exec (fuel+1) m s.st s.frame rest env := by
  have getMask : s.frame.get 7 = some (.i64 (s.ws 7)) := by
    simpa [Snapshot.frame, idx.params, idx.locals] using mask
  have getIndex : ({s.frame with values := .i64 (s.ws 7) :: s.frame.values} : Wasm.Locals).get 9 =
      some (.i64 (s.ws 9)) := by
    simpa [Snapshot.frame, idx.params, idx.locals] using idx.index
  unfold bit shifted at clear
  simp only [maskProgram, List.cons_append, List.nil_append]
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [getMask]
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [getIndex]
  simp only [Wasm.exec, Wasm.execOne.eq_def, clear, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

def Clear (s : Snapshot α) : Prop :=
  s.ls[6]? = some (.i64 (s.ws 7)) ∧
  ∀ k, s.ws 9 ≤ k → k < s.ws 6 → bit (s.ws 7) k = 0

theorem clear_zero (s : Snapshot α) (mask : s.ls[6]? = some (.i64 0)) (nil : s.ws 7 = 0) :
    Clear s := by
  refine ⟨by rw [nil, mask], ?_⟩
  intro k _ _
  simp [bit, shifted, nil]

#print axioms Indexed.unmarked
#print axioms clear_zero

end LeanExe.X86.Loop
