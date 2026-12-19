module

public import DirectX86.HostCall
public import DirectX86.CommandProof

@[expose] public section

namespace LeanExe.X86.Command
open LeanExe.X86.Link

/-- For each Preview 1 entry, relate the actual dispatch arguments in the
linked machine state to the host invocation in the source semantics. -/
def Delivers (m : Wasm.Module) (o e : Disk) (start : Nat) : Prop :=
  ∃ code entry, interfaceAt o e start = some (code, entry) ∧
    ∀ idx : Fin 3, Dispatch.Transfers m idx.val
      (((fileBytes (e.read code 66) 66).drop (22 * idx.val)).take 22)

theorem Wired.delivers {m : Wasm.Module} {o e : Disk} {start : Nat}
    (h : Wired m o e start) : Delivers m o e start := by
  obtain ⟨code, entry, here, run⟩ := h.dispatch
  exact ⟨code, entry, here, fun idx => (run idx).transfers (by omega)⟩

#print axioms Wired.delivers

end LeanExe.X86.Command
