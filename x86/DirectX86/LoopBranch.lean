module

public import DirectX86.LocalFlow

/-! An ordinary sequence followed by a branch to the innermost
zero-parameter loop. The body of the compiler is an iterative for-in. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Native

private theorem iter (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack)
    (p : Wasm.Program) (t : Target) (step : Wasm.Instruction → State → Build (ForInStep State))
    (finish : State → Build (Option Stack))
    (h : ∀ i ∈ p, ∀ st, step i (none, st) = do
      let u ← plain m f base st i
      pure (.yield (none, u)))
    (last : ∀ st, (forIn [Wasm.Instruction.br 0] (none, st) step >>= finish) = do
      branch f base st t
      pure none) :
    (forIn (p ++ [.br 0]) (none, s) step >>= finish) =
      (plainList m f base s p >>= fun result => do
        match result with
        | some u => branch f base u t; pure none
        | none => pure none) := by
  induction p generalizing s with
  | nil => simp only [List.nil_append, last, plainList, pure_bind]
  | cons i p ih =>
    have next := ih (h := fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.cons_append, List.forIn_cons, h i List.mem_cons_self, bind_assoc,
      pure_bind, plainList, next]

theorem sequence_br (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (s : Stack) (p : Wasm.Program) (t : Target) (ok : ∀ i ∈ p, straight i = true) :
    Native.sequence m f (depth+1) (t :: targets) s (p ++ [.br 0]) =
      (plainList m f s.length s p >>= fun result => do
        match result with
        | some u => branch f s.length u t; pure none
        | none => pure none) := by
  rw [Native.sequence.eq_2]
  refine iter m f s.length s p t _ _ ?_ ?_
  · intro i mem st
    have valid := ok i mem
    cases i <;> first | rfl | contradiction
  · intro st
    simp only [List.forIn_cons, List.getElem?_cons_zero, bind_assoc, pure_bind]

def back (b : Builder) (label : Label) : Builder :=
  {b with code := [0xe9,0,0,0,0].foldl ByteArray.push b.code
          links := b.links.push (b.code.size+1,label)}

theorem branch_empty (f : Frame) (label : Label) (b : Builder) (s : Stack) :
    (branch f s.length s ⟨label,s.length,[]⟩).run b = .ok ((), back b label) := by
  simp [branch, consume, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, jump,
    rel, raw, TextBuffer.append_bytes, here, TextBuffer.size_bytes, StateT.run, StateT.bind, StateT.pure, bind, pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, Except.pure, back]

theorem Flow.back_edge {c : Context} {a d : Point} {ps ls : List Wasm.Value}
    {p : Wasm.Program} {bytes : List UInt8} {peak steps : Nat}
    (h : Flow c a d ps ls p bytes peak steps) (base : c.base = a.types.length)
    (shape : d.types = a.types) (depth : Nat) (targets : List Target) (label : Label)
    (b : Builder) :
    (Native.sequence c.m c.f (depth+1) (⟨label,c.base,[]⟩ :: targets) a.types (p ++ [.br 0])).run b =
      .ok (none, back (extend b bytes peak) label) := by
  have run := h.compile b []
  rw [List.append_nil, plainList, shape, base] at run
  rw [sequence_br _ _ _ _ _ _ _ h.simple, base, StateT.run_bind, run]
  change ((branch c.f a.types.length a.types ⟨label,a.types.length,[]⟩ >>= fun _ => pure none) :
    Build (Option Stack)).run (extend b bytes peak) = _
  rw [StateT.run_bind, branch_empty]
  rfl

theorem Flow.break_zero {c : Context} {a d : Point} {ps ls : List Wasm.Value}
    {p : Wasm.Program} {bytes : List UInt8} {peak steps : Nat}
    (h : Flow c a d ps ls p bytes peak steps)
    {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α) :
    Wasm.exec (fuel+1) c.m st (a.source c) (p ++ [.br 0]) env =
      .Break 0 st (d.source (c.update ps ls)) := by
  rw [h.wasm]
  simp only [Wasm.exec, Wasm.execOne.eq_def]

#print axioms Flow.back_edge
#print axioms Flow.break_zero

end LeanExe.X86.Slot
