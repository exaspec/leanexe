module

public import DirectX86.StageSplit

/-! The linked record block exports the same stage interface as
straight-line code, with a heap trace in its postcondition. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Dispatch LeanExe.X86.Native LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Bounds

variable {α : Type}

theorem counted_stage {l : Layout} {m : Wasm.Module} {p : Wasm.Program} {d : Builder}
    (compiled : (sequence m slotFrame 9 [] [] (counted p)).run blockBuilder = .ok (some [], d))
    (body : ScanRun m l.entered p) (room : 16 ≤ l.n) (env : Wasm.HostEnv α) (X : Setting) (base : U64)
    (s : Snapshot α) (r : IntRegs) (v : MachineView) (fuel : Nat) :
    Stage (scanContext m env X fuel) (counted p) blockBuilder d
      (input l X base s r v fuel) (resultAt l X base s r v) := by
  refine ⟨compiled, ?_⟩
  rintro st ls a u ⟨e1, e2, e3, e4, size, plan, enough, init⟩
  subst st ls a u
  have joined := composed_scan compiled body room env X base r v fuel size plan enough
  exact joined.run s.st s.frame r v ⟨rfl, rfl, rfl, rfl, size, plan, enough, init⟩

def Staged (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  CountedCertificate src m o e start next ∧
  ∃ pos d out, locate o e .code = some pos ∧
    let atBlock := pos+(next-1224)
    Native.link (region d (e.bytes (atBlock+1306) 5036)) = .ok out ∧
    out.data.toList.take 1306 = e.bytes atBlock 1306 ∧
    ∀ addr pre post sp n, 16 ≤ n →
      let l := slice e pos (next-1190) addr pre post sp n
      l.entered.text = pre ++ ((e.bytes atBlock 1306).map UInt8.toBitVec ++ post) ∧
      ∀ {α : Type} (env : Wasm.HostEnv α) X base (s : Snapshot α) r v fuel,
        Stage (scanContext m env X fuel) (counted (core m)) blockBuilder d
          (input l X base s r v fuel) (resultAt l X base s r v)

theorem CountedCertificate.staged {src : ByteArray} {m : Wasm.Module}
    {o e : Disk} {start next : Nat} (cert : CountedCertificate src m o e start next) :
    Staged src m o e start next := by
  obtain ⟨pos, loc, ⟨d, out, comp, _, _, linked, bytes, _⟩, runs⟩ := cert.2.2
  refine ⟨cert, pos, d, out, loc, linked, bytes, ?_⟩
  intro addr pre post sp n room l
  obtain ⟨eq, _⟩ := runs addr pre post sp n room
  obtain ⟨q, atQ, _, scans⟩ := cert.1.2.2
  have same := Option.some.inj (atQ.symm.trans loc)
  subst q
  have scan : ScanRun m l.entered (core m) := by
    have shape : l.entered = slice e pos (next-1190) addr
        (pre ++ initBytes.map UInt8.toBitVec) post sp n := by simp only [l, Layout.entered, slice]
    rw [shape]
    intro β
    exact scans addr (pre ++ initBytes.map UInt8.toBitVec) post sp n room (α := β)
  exact ⟨eq, fun {β} => counted_stage (α := β) comp scan room⟩

#print axioms counted_stage
#print axioms CountedCertificate.staged

end LeanExe.X86.Loop
