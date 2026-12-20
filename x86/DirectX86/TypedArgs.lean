module

public import DirectX86.TypedCall
public import DirectX86.ControlActive

/-! A native call consumes the top portion of the operand stack.
The vector points at the lowest of those slots. Source and native
arguments have opposite order, and the older operands stay live. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

theorem params_snoc (ps : List ValueType) (t : ValueType) (ws : Words) :
    params (ps ++ [t]) ws = params ps ws ++ [decode t (ws ps.length)] := by
  simp only [params, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_cons, List.map_nil, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.getElem?_append_left (List.mem_range.mp hi)]

theorem Fits.arguments {ws : Words} {k : Nat} {ps ts : List ValueType} {vs : List Value}
    (ok : Fits ws k (ps.reverse ++ ts) vs) :
    ∃ rest, vs = (params ps (fromSlot ws (k+ts.length))).reverse ++ rest ∧ Fits ws k ts rest := by
  induction ps using List.reverseRecOn generalizing vs with
  | nil => exact ⟨vs, rfl, ok⟩
  | append_singleton ps t ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append] at ok
    cases ok with
    | cons top tail =>
      obtain ⟨rest, eq, fit⟩ := ih tail
      refine ⟨rest, ?_, fit⟩
      rw [params_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons_append, ← top.read, eq, List.length_append, List.length_reverse, fromSlot]
      rw [show k+(ps.length+ts.length) = k+ts.length+ps.length by omega]

theorem Source.step {m : Module} {j depth : Nat} {fn : Function} {ws : Words}
    {ps ts : List ValueType} {v : Value} (rest : List Value)
    (h : Source m j fn (fromSlot ws (ps.length+ts.length)) v depth) :
    ∀ {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α) (q : Program),
      exec (fuel+depth+2) m st (state ps ws
        ((params fn.params (fromSlot ws (ps.length+ts.length))).reverse ++ rest))
        (.call (m.imports.length+j) :: q) host =
      exec (fuel+depth+2) m st (state ps (put ws (ps.length+ts.length) (bits v)) (v :: rest)) q host := by
  intro α fuel st host q
  rw [state, state, params_keep (Nat.le_add_right _ _), exec, execOne.eq_def]
  simp only [h fuel st host rest]

#print axioms Fits.arguments
#print axioms Source.step

end LeanExe.X86.Native.Typed
