module

public import DirectX86.CountedRun
public import DirectX86.SequenceAppend

/-! A balanced Wasm region can be compiled in front of any suffix.
The linked interval has a separate file equality with all fixups made. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Link

def regionOK (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (s : Stack) (code : Wasm.Program) (init : Builder) (e : Disk)
    (pos size slots extra : Nat) : Bool :=
  match (sequence m f (depth+1) targets s code).run init with
  | .ok (some last, b) =>
    decide (last = s) && b.code.size == size && b.slots == slots &&
    match link (Loop.region b (e.bytes (pos+size) extra)) with
    | .ok out => e.agrees pos size ⟨⟨out.data.toList.take size⟩⟩
    | .error _ => false
  | _ => false

def CompiledRegion (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (s : Stack) (code : Wasm.Program) (init : Builder) (e : Disk)
    (pos size slots extra : Nat) : Prop :=
  ∃ b out, (sequence m f (depth+1) targets s code).run init = .ok (some s, b) ∧
    b.code.size = size ∧ b.slots = slots ∧
    link (Loop.region b (e.bytes (pos+size) extra)) = .ok out ∧
    out.data.toList.take size = e.bytes pos size ∧
    ∀ rest, (sequence m f (depth+1) targets s (code ++ rest)).run init =
      (sequence m f (depth+1) targets s rest).run b

theorem checked_region {m : Wasm.Module} {f : Frame} {depth : Nat} {targets : List Target}
    {s : Stack} {code : Wasm.Program} {init : Builder} {e : Disk} {pos size slots extra : Nat}
    (ok : regionOK m f depth targets s code init e pos size slots extra = true) :
    CompiledRegion m f depth targets s code init e pos size slots extra := by
  unfold regionOK at ok
  split at ok
  next last b built =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨eq, len⟩, peak⟩, bytes⟩ := ok
    subst last
    split at bytes
    next out linked =>
      exact ⟨b, out, built, len, peak, linked, Disk.agrees_bytes bytes,
        fun rest => sequence_balance rest built⟩
    · contradiction
  · contradiction

#print axioms checked_region

end LeanExe.X86.Native
