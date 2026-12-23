module

public import DirectX86.RecordUpdates
public import DirectX86.Wrap

/-! The full expression feeding the load in the release loop. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link

def address32 (ws : Words) : Point :=
  wrapped (initialPoint (finalPoint ws).words) 13

theorem address32_word (ws : Words) :
    (address32 ws).words 13 = (low32 (ws 3 + ws 9 * 8)).toUInt64 := rfl

def wrapOK (o e : Disk) (start : Nat) : Bool :=
  match locate o e .code with
  | some pos => e.agrees (pos+start+105) 18 (wrapBytes 13).toByteArray
  | none => false

def Address32 (m : Wasm.Module) (o e : Disk) (start : Nat) : Prop :=
  ∃ pos, locate o e .code = some pos ∧
    ∀ (f : Native.Frame) (ps ls : List Wasm.Value) (n : Nat) (ws : Words),
      (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some f.locals →
      16 ≤ n →
      (Wasm.Locals.mk ps ls []).get 3 = some (.i64 (ws 3)) →
      (Wasm.Locals.mk ps ls []).get 9 = some (.i64 (ws 9)) →
      Segment ⟨m, f, 0, n, ps, ls⟩ (initialPoint ws) (address32 ws)
        (addressProgram ++ [.wrapI64]) (e.bytes (pos+start) 123) 16 17

theorem ChildSegment.address {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start : Nat}
    (h : ChildSegment src m o e start) (ok : wrapOK o e start = true) :
    Address32 m o e start := by
  obtain ⟨original, pos, loc, segment⟩ := h
  obtain ⟨_, _, _, shape, _⟩ := original.2
  simp only [wrapOK, loc] at ok
  have same := Disk.agrees_bytes ok
  rw [List.toList_data_toByteArray] at same
  refine ⟨pos, loc, ?_⟩
  intro f ps ls n ws lookup room obj idx
  have fields := Option.some.inj (lookup.symm.trans shape)
  let c : Context := ⟨m, f, 0, n, ps, ls⟩
  have endStep := Segment.wrap (c := c) (a := initialPoint (finalPoint ws).words)
    (i := 13) (Nat.zero_le _) (by change f.locals.length + 0 = 13; rw [fields]; rfl)
    (show 13 < n by omega) (by decide) (by decide +kernel)
  rw [e.split (pos+start) 105 18, ← same]
  exact (segment f ps ls n ws lookup room obj idx).append endStep

#print axioms ChildSegment.address
#print axioms address32_word

end LeanExe.X86.Slot
