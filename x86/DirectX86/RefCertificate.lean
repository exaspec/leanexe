module

public import DirectX86.RefResult

/-! Attach the scan to its compiler result and the actual release
helper of a linked command. All offsets use one code location. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Link LeanExe.X86.Slot

def tailOK (o e : Disk) (next : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some pos => e.agrees (pos+(next-1190)+86+448) 656 ⟨⟨releaseBytes⟩⟩

def ScanCertificate (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  StoreCertificate src m o e start next ∧ core m = nullBody release ∧
  ∃ pos, locate o e .code = some pos ∧
    CompiledLoop m (core m) e (pos+(next-1190)) ∧
    ∀ addr pre post sp n, 16 ≤ n →
      ScanRun m (slice e pos (next-1190) addr pre post sp n) (core m)

theorem certify_scan {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (store : StoreCertificate src m o e start next)
    (types : (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some slotFrame.locals)
    (source : core m = nullBody release) (ok : nullOK o e start next = true)
    (checked : tailOK o e next = true) :
    ScanCertificate src m o e start next := by
  have verified := store.1.1
  obtain ⟨pos, loc, produced, _⟩ := verified.2
  obtain ⟨p, hp, shapes⟩ := verified.1.2
  obtain ⟨q, hq, loops⟩ := verified.1.1.2.2
  have eq := Option.some.inj (hp.symm.trans loc)
  have eq' := Option.some.inj (hq.symm.trans loc)
  subst p q
  simp only [tailOK, loc] at checked
  let body := pos+(next-1190)+86
  have bytes : releaseBytes = e.bytes (body+448) 656 := Disk.agrees_bytes checked
  refine ⟨store, source, pos, loc, produced, ?_⟩
  intro addr pre post sp n room
  have valid := (loops addr pre post sp n (by omega)).1
  have shape := (shapes addr pre post sp n (by omega)).1
  have code := nullable verified.1.1.1.1 loc types ok addr pre post sp n room
  have tail : (slice e pos (next-1190) addr pre post sp n).middle.drop 448 = releaseBytes := by
    simp only [slice]
    rw [e.split body 448 656, bytes, List.drop_left' (by simp [Disk.bytes])]
  rw [source]
  intro α
  exact scan_run valid shape code tail room (α := α)

#print axioms certify_scan

end LeanExe.X86.Loop
