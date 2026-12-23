module

public import DirectX86.SlotPair
public import DirectX86.SlotFile

/-! The same adjacent multiply and add occur in each command.
Use proved intervals, including their actual file lengths and offsets. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link

def MultiplyAdd (o e : Disk) (off pos : Nat) : Prop :=
  ∃ code, locate o e .code = some code ∧ off + 55 ≤ o.length 1 ∧
    ∀ x y z : UInt64,
      Pair pos ((e.bytes (code + off) 28).map UInt8.toBitVec)
        ((e.bytes (code + (off+28)) 27).map UInt8.toBitVec) x y z (y*z) (x+y*z) ∧
      ∀ {α : Type} (fuel : Nat) (m : Wasm.Module) (st : Wasm.Store α)
        (env : Wasm.HostEnv α) (ps ls rest : List Wasm.Value),
        Wasm.exec (fuel+1) m st ⟨ps, ls, .i64 z :: .i64 y :: .i64 x :: rest⟩
          [.mulI64, .addI64] env =
          .Fallthrough st ⟨ps, ls, .i64 (x+y*z) :: rest⟩

theorem Sites.multiplyAdd {o e table rows : Disk} {count : Nat}
    (h : Sites o e table rows count) (i : Nat) {off pos : Nat} (valid : i + 1 < count)
    (atFirst : offset rows i = off) (atSecond : offset rows (i+1) = off+28)
    (mul : patternAt table (index rows i) = ⟨pos+1, .mul⟩)
    (add : patternAt table (index rows (i+1)) = ⟨pos, .add⟩) :
    MultiplyAdd o e off pos := by
  obtain ⟨_, code, found, sites⟩ := h
  have h1 := sites i (by omega)
  have h2 := sites (i+1) valid
  simp only [mul, add, atFirst, atSecond, Pattern.len] at h1 h2
  refine ⟨code, found, h2.2.1, fun x y z => ?_⟩
  exact ⟨pair (h1.2.2.computes y z) (h2.2.2.computes x (y*z)),
    fun fuel m st env ps ls rest => source_pair .mul .add x y z fuel m st env ps ls rest⟩

#print axioms Sites.multiplyAdd

end LeanExe.X86.Slot
