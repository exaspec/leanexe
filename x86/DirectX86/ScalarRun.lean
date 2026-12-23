module

public import DirectX86.ScalarLoop

/-! The source result and the matching machine state at loop exit. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def ScalarRun (m : Wasm.Module) (l : Layout) (p : Wasm.Program) : Prop :=
  ∀ {α : Type} (env : Wasm.HostEnv α) X (s : Snapshot α) r v fuel,
    Indexed s → Clear s → s.ws 9 ≤ s.ws 6 →
    (s.ws 6).toNat - (s.ws 9).toNat ≤ fuel →
    l.Here X 0 s.ws r v →
    Path X (fun b w => ∃ us : Words,
      us 9 = s.ws 6 ∧ (∀ i, i ≠ 9 → i ≠ 13 → i ≠ 14 → us i = s.ws i) ∧
      l.Here X 1272 us b w ∧ Keeps r b ∧ Outside X l.sp l.n v w ∧
      Wasm.execOne (fuel+2) m s.st s.frame (stmt p) env =
        .Break 0 s.st ⟨s.ps, s.ls.set 8 (.i64 (s.ws 6)), []⟩) r v

theorem scalar_run {m : Wasm.Module} {l : Layout} (h : Valid m l)
    (shape : ScalarCode l) (child : Wasm.Program) : ScalarRun m l (maskProgram child) := by
  intro α env X s r v fuel idx clear le enough init
  have base : Preserved X l s r v s r v := by
    refine ⟨clear, rfl, rfl, ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl, .refl⟩
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp idx.index
    rw [← eq, List.set_getElem_self lt]
  have run := iterations (minFuel := 0) (I := Preserved X l s r v) h (preserved_stable s r v)
    (body_scalar (X := X) h shape env child s r v) s r v fuel idx le (by omega) base init
  refine run.bind ?_
  rintro b w ⟨t, _, _, done, ⟨_, st, ps, ls, words, regs, out⟩, fin, result⟩
  refine .done ⟨tested t.ws, done, ?_, fin, regs, out, ?_⟩
  · intro i ix a c
    simp only [tested, compared, args, put, a, c, ↓reduceIte]
    exact words i ix a c
  · rw [result, Snapshot.frame, st, ps, ls, done]

#print axioms scalar_run

end LeanExe.X86.Loop
