module

public import DirectX86.CountedStart

/-! The counted loop starts before the index initializer. After the
exit it resumes any source continuation at the original block depth. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def Layout.entered (l : Layout) := {l with pre := l.pre ++ initBytes.map UInt8.toBitVec}

def CountedRun (m : Wasm.Module) (l : Layout) (code : Wasm.Program) : Prop :=
  ∀ {α : Type} (env : Wasm.HostEnv α) (X : Setting) base (s : Snapshot α) r v fuel,
    Sized s → Plan X l.entered base r v [] s.reset → (s.ws 6).toNat + 2 ≤ fuel →
    At X l.start l.entered.text l.sp l.n s.ws l.pre.length r v →
    let t := s.reset.walk (s.ws 6).toNat
    Path X (fun b w => Indexed t ∧ t.ws 9 = s.ws 6 ∧ t.ws 6 = s.ws 6 ∧
      l.entered.Here X 1272 (tested t.ws) b w ∧ preserve r b ∧
      History X l.entered base s.reset v (s.ws 6).toNat w ∧
      ∀ rest, Wasm.exec (fuel+3) m s.st s.frame (code ++ rest) env =
        Wasm.exec (fuel+3) m t.st t.frame rest env) r v

theorem counted_run {m : Wasm.Module} {p : Wasm.Program} {l : Layout}
    (run : ScanRun m l.entered p) (room : 16 ≤ l.n) :
    CountedRun m l (counted p) := by
  intro α env X base s r v fuel size plan enough init t
  have first := reset_code s room X l.start l.sp r v l.pre
    ((l.first ++ (l.middle ++ l.last)).map UInt8.toBitVec ++ l.post)
  simp only [Layout.entered, Layout.text, List.append_assoc] at init
  refine .more (first init) ?_
  rintro a u ⟨atA, keep, out⟩
  have header : l.entered.Here X 0 s.reset.ws a u := by
    simpa only [Layout.Here, Layout.entered, Layout.text, List.length_append, List.length_map,
      Nat.add_zero, List.append_assoc] using atA
  have ready := plan.ready.frame (b := a) (fun g x y _ => keep g x y) out
  have count : s.reset.remaining = (s.ws 6).toNat := by
    change (s.ws 6).toNat - 0 = _
    rfl
  have loop := run env X base s.reset a u fuel size.reset ready (Nat.zero_le _)
    (by rwa [count]) header
  rw [count] at loop
  refine loop.bind ?_
  rintro b w ⟨idx, full, width, endAt, regs, history, was⟩
  refine .done ⟨idx, full, width, endAt, fun g x y z => (regs g x y z).trans (keep g x y),
    history.before out, ?_⟩
  exact fun rest => counted_source (t := t) size rest was

#print axioms counted_run

end LeanExe.X86.Loop
