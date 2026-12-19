module

public import DirectX86.CountedCompile

/-! Tie initialization, the enclosing block, all branches and the
source continuation to one contiguous interval of the linked file. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Link LeanExe.X86.Native

def blockBuilder : Builder :=
  {labels := #[some 6341, some 6321, none, none, none]}

def countedOK (m : Wasm.Module) (o e : Disk) (next : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some pos =>
    let start := pos+(next-1224)
    1224 ≤ next && e.agrees start 34 ⟨⟨initBytes⟩⟩ &&
      regionOK m slotFrame 8 [] [] (counted (core m)) blockBuilder e start 1306 16 5036

def CountedCertificate (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  ScanCertificate src m o e start next ∧ recordArm m = some (counted (core m)) ∧
  ∃ pos, locate o e .code = some pos ∧
    let atBlock := pos+(next-1224)
    CompiledRegion m slotFrame 8 [] [] (counted (core m)) blockBuilder e atBlock 1306 16 5036 ∧
    ∀ addr pre post sp n, 16 ≤ n →
      let l := slice e pos (next-1190) addr pre post sp n
      l.entered.text = pre ++ ((e.bytes atBlock 1306).map UInt8.toBitVec ++ post) ∧
      CountedRun m l (counted (core m))

theorem certify_counted {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (scan : ScanCertificate src m o e start next)
    (source : recordArm m = some (counted (core m))) (ok : countedOK m o e next = true) :
    CountedCertificate src m o e start next := by
  obtain ⟨pos, loc, _, runs⟩ := scan.2.2
  simp only [countedOK, loc, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨enough, init⟩, compile⟩ := ok
  have bytes : initBytes = e.bytes (pos+(next-1224)) 34 := Disk.agrees_bytes init
  refine ⟨scan, source, pos, loc, checked_region compile, ?_⟩
  intro addr pre post sp n room l
  have eq : l.entered = slice e pos (next-1190) addr
      (pre ++ initBytes.map UInt8.toBitVec) post sp n := by simp only [l, Layout.entered, slice]
  refine ⟨?_, counted_run (l := l) ?_ room⟩
  rw [eq, slice_text, e.split (pos+(next-1224)) 34 1272,
    show pos + (next-1224) + 34 = pos + (next-1190) by omega, bytes]
  simp only [List.map_append, List.append_assoc]
  rw [eq]
  exact runs addr _ post sp n room

#print axioms certify_counted

end LeanExe.X86.Loop
