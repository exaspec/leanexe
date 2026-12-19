module

public import DirectX86.RefStep

/-! From the initial resources, reach the loop exit with exactly the
specified final frame and heap updates. No step proof from a caller. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def Snapshot.remaining {α : Type} (s : Snapshot α) : Nat :=
  (s.ws 6).toNat - (s.ws 9).toNat

def ScanRun (m : Wasm.Module) (l : Layout) (p : Wasm.Program) : Prop :=
  ∀ {α : Type} (env : Wasm.HostEnv α) (X : Setting) base (s : Snapshot α) r v fuel,
    Indexed s → Ready X l base s r v → s.ws 9 ≤ s.ws 6 → s.remaining + 2 ≤ fuel →
    l.Here X 0 s.ws r v →
    let t := s.walk s.remaining
    Path X (fun b w => Indexed t ∧ t.ws 9 = s.ws 6 ∧ t.ws 6 = s.ws 6 ∧
      l.Here X 1272 (tested t.ws) b w ∧ preserve r b ∧ History X l base s v s.remaining w ∧
      Wasm.execOne (fuel+2) m s.st s.frame (stmt p) env = .Break 0 t.st t.frame) r v

theorem scan_run {m : Wasm.Module} {l : Layout} (h : Valid m l)
    (scalar : ScalarCode l) (shape : Nullable m l)
    (tail : l.middle.drop 448 = releaseBytes) (room : 16 ≤ l.n) :
    ScanRun m l (nullBody release) := by
  intro α env X base s r v fuel idx ready le enough init t
  have start : Progress X l base s r v s r v :=
    ⟨ready, fun _ _ _ _ => rfl, 0, rfl, rfl, .start .refl⟩
  unfold Snapshot.remaining at enough
  have run := iterations (minFuel := 2) (I := Progress X l base s r v) h progress_stable
    (body_scan h scalar shape tail room env s r v) s r v fuel idx le (by omega) start init
  refine run.bind ?_
  rintro b w ⟨u, ok, bound, done, ⟨_, regs, k, eq, len, history⟩, fin, result⟩
  rw [done] at len
  have count : k = s.remaining := by unfold Snapshot.remaining; omega
  subst k u
  exact .done ⟨ok, done, bound, fin, regs, history, result⟩

#print axioms scan_run

end LeanExe.X86.Loop
