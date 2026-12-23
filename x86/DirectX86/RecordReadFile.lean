module

public import DirectX86.RecordRead

/-! Identify the three intervals with one contiguous slice of the file. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link LeanExe.X86.Native

def ChildRead (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  ChildLoad src m o e start next ∧
    releasePieces m = some (readProgram, advanceProgram ++ [.br 0]) ∧
    ∃ pos one two three, locate o e .code = some pos ∧
      e.bytes (pos+start) 210 = one ++ two ++ three ∧
      one.length = 123 ∧ two.length = 55 ∧ three.length = 32 ∧
      ∀ (f : Frame) (ps ls : List Wasm.Value) (n : Nat) (ws : Words),
        (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some f.locals →
        (List.length ps) = 1 → (List.length ls) = 12 → 16 ≤ n →
        (Wasm.Locals.mk ps ls []).get 3 = some (.i64 (ws 3)) →
        (Wasm.Locals.mk ps ls []).get 9 = some (.i64 (ws 9)) →
        ReadStep m f ps ls n ws one two three

theorem ChildLoad.read {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (h : ChildLoad src m o e start next) (seg : ChildSegment src m o e start) :
    ChildRead src m o e start next := by
  refine ⟨h, ?_⟩
  obtain ⟨_, ⟨p, posP, address⟩, ⟨program, _, q, _, _, _, posQ, _, _, _, _, _, reuse⟩,
    _, pos, _, _, _, loc, _, _, _, _, _, emit, _, load⟩ := h
  have eqP := Option.some.inj (posP.symm.trans loc)
  have eqQ := Option.some.inj (posQ.symm.trans loc)
  subst p q
  refine ⟨?_, pos, e.bytes (pos+start) 123, e.bytes (pos+start+123) 55,
    e.bytes (pos+(start+178)) 32, loc, ?_, by simp [Disk.bytes], by simp [Disk.bytes],
    by simp [Disk.bytes], ?_⟩
  · simpa [readProgram, List.append_assoc] using program
  · rw [e.split (pos+start) 178 32, e.split (pos+start) 123 55, Nat.add_assoc pos start 178]
  intro f ps ls n ws fields params locals room obj idx
  obtain ⟨_, _, _, shape, _⟩ := seg.1.2
  have len : f.locals.length = 13 := by rw [Option.some.inj (fields.symm.trans shape)]; rfl
  exact read_step (address f ps ls n ws fields room obj idx)
    (fun us => (reuse f ps ls n us fields params locals (by omega)).1)
    (fun b => emit f b len) load (by simp [Disk.bytes]) (by simp [Disk.bytes]) room

#print axioms ChildLoad.read

end LeanExe.X86.Slot
