module

public import DirectX86.NullBody

/-! All remaining slots may be arbitrarily interleaved marked and
unmarked fields, provided the marked ones contain null. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def EmptyRun (m : Wasm.Module) (l : Layout) (p : Wasm.Program) : Prop :=
  ∀ {α : Type} (env : Wasm.HostEnv α) (X : Setting) (s : Snapshot α) r v fuel,
    Indexed s → EmptyFields X l s r v → s.ws 9 ≤ s.ws 6 →
    (s.ws 6).toNat - (s.ws 9).toNat + 1 ≤ fuel →
    l.Here X 0 s.ws r v →
    Path X (fun b w => ∃ t : Snapshot α, Indexed t ∧ FrameEffect s t ∧
      t.ws 9 = s.ws 6 ∧ l.Here X 1272 (tested t.ws) b w ∧
      preserve r b ∧ Outside X l.sp l.n v w ∧
      Wasm.execOne (fuel+2) m s.st s.frame (stmt p) env =
        .Break 0 s.st ⟨s.ps, t.ls, []⟩) r v

theorem empty_run {m : Wasm.Module} {l : Layout} (h : Valid m l)
    (scalar : ScalarCode l) (shape : Nullable m l) (room : 16 ≤ l.n)
    (drop : Wasm.Program) : EmptyRun m l (nullBody drop) := by
  intro α env X s r v fuel idx fields le enough init
  have base : EmptyInvariant X l s r v s r v :=
    ⟨fields, .refl _, fun _ _ _ _ => rfl, .refl⟩
  have run := iterations (minFuel := 1) (I := EmptyInvariant X l s r v) h (empty_stable s r v)
    (body_empty (X := X) h scalar shape room env drop s r v)
    s r v fuel idx le (by omega) base init
  refine run.bind ?_
  rintro b w ⟨t, ok, _, done, ⟨_, eff, regs, out⟩, fin, result⟩
  refine .done ⟨t, ok, eff, done, fin, regs, out, ?_⟩
  rw [result, Snapshot.frame, eff.store, eff.params]

#print axioms empty_run

end LeanExe.X86.Loop
