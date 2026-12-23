module

public import DirectX86.LinearState

/-! No machine step is needed when only the source stack changes.
A dropped operand leaves an arbitrary scratch word, which can be reused. -/

@[expose] public section

namespace LeanExe.X86.Slot.Linear

theorem nop (m : Wasm.Module) (k n h : Nat) :
    Advances m k n h h [.nop] [] 0 0 := by
  intro ws
  refine ⟨ws, by simp [straight], ?_, ?_, ?_⟩
  · intro b rest
    simp only [List.singleton_append, extend, Nat.max_zero, List.foldl_nil]
    exact plain_cons rest (by rfl)
  · intro α fuel st env rest
    simp only [List.singleton_append, Wasm.exec, Wasm.execOne.eq_def]
    rfl
  · intro X start sp a v pre post body init
    exact ⟨init, fun _ _ _ => rfl, Outside.refl⟩

theorem drop (m : Wasm.Module) (k n h : Nat) :
    Advances m k n (h+1) h [.drop] [] 0 0 := by
  intro ws
  refine ⟨ws, by simp [straight], ?_, ?_, ?_⟩
  · intro b rest
    simp only [List.singleton_append, extend, Nat.max_zero, List.foldl_nil]
    apply plain_cons
    simp only [callee, point, List.replicate_succ, Native.plain, List.length_cons,
      Nat.zero_lt_succ, ↓reduceIte]
    rfl
  · intro α fuel st env rest
    simp only [List.singleton_append, Wasm.exec, Wasm.execOne.eq_def, Point.source, point, values]
    rfl
  · intro X start sp a v pre post body init
    exact ⟨init, fun _ _ _ => rfl, Outside.refl⟩

#print axioms nop
#print axioms drop

end LeanExe.X86.Slot.Linear
