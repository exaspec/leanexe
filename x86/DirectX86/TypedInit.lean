module

public import DirectX86.TypedSpan
public import DirectX86.ControlInitialize

/-! Correspondence between the typed zero values of the source and all-zero
words stored in the fixed local slots. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

theorem params_append (ps : List ValueType) (t : ValueType) (ws : Words) :
    params (ps ++ [t]) ws = params ps ws ++ [decode t (ws ps.length)] := by
  simp only [params, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.getElem?_append_left (List.mem_range.mp hi)]
  · simp

theorem initial (ps ls : List ValueType) (ws : Words) (valid : ls.all scalar = true) :
    params (ps ++ ls) (zeroLocals ws ps.length ls.length) =
      params ps ws ++ ls.map ValueType.zero := by
  induction ls using List.reverseRecOn with
  | nil => simp [zeroLocals]
  | append_singleton ls t ih =>
    simp only [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, and_true] at valid
    have zero : decode t 0 = t.zero := by
      have := valid.2
      cases t <;> first | rfl | contradiction
    rw [← List.append_assoc, params_append, List.length_append, List.length_append,
      show [t].length = 1 by rfl, zeroLocals, params_keep (by simp), ih valid.1]
    simp [put, zero]

theorem Runs.zero {k n l : Nat} {text : List Byte} {ws : Words}
    (space : k+l ≤ n) (ok : checkZero text k l = true) :
    Runs text n (15*k) (localStart k l) ws (zeroLocals ws k l) := by
  induction l with
  | zero => exact Runs.refl
  | succ l ih =>
    simp only [checkZero, Bool.and_eq_true] at ok
    obtain ⟨⟨prev, store⟩, bytes⟩ := ok
    refine Runs.join (ih (by omega) prev) ?_
    have step : Interval n (zeroLocals ws k l) (zeroLocals ws k (l+1)) (pushLiteral 0 (k+l)) 2 :=
      Interval.fill (arg := .literal 0) trivial (by omega) store rfl
    have pc : localStart k (l+1) = localStart k l + (pushLiteral 0 (k+l)).length := by
      rw [show (pushLiteral 0 (k+l)).length = 18 from rfl]
      unfold localStart
      omega
    rw [pc]
    intro X base sp a v start
    exact inside step bytes start

#print axioms initial
#print axioms Runs.zero

end LeanExe.X86.Native.Typed
