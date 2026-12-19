module

public import DirectX86.SlotLower

/-! Isolate the straight-line part of the stack compiler. A successful
step supplies the actual builder for the remainder of the program. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Native

def plainList (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) :
    Wasm.Program → Build (Option Stack)
  | [] => pure (some s)
  | i :: rest => plain m f base s i >>= fun next => plainList m f base next rest

theorem plain_cons {m : Wasm.Module} {f : Frame} {base : Nat} {s t : Stack}
    {i : Wasm.Instruction} {b c : Builder} (p : Wasm.Program)
    (h : (plain m f base s i).run b = .ok (t, c)) :
    (plainList m f base s (i :: p)).run b = (plainList m f base t p).run c := by
  rw [plainList, StateT.run_bind, h]
  rfl

def pushLocal (i dst : Nat) : List UInt8 :=
  ([0x48,0x8b,0x84,0x24] : List UInt8) ++ word (8*i) ++
    (([0x48,0x89,0x84,0x24] : List UInt8) ++ word (8*dst))

def pushLiteral (x : UInt64) (dst : Nat) : List UInt8 :=
  ([0x48,0xb8] : List UInt8) ++ le 8 x.toNat ++
    (([0x48,0x89,0x84,0x24] : List UInt8) ++ word (8*dst))

theorem emit_local (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) (b : Builder)
    {i dst : Nat} (valid : f.locals[i]? = some .i64) (atDst : f.locals.length + s.length = dst)
    (fits : 8 * (dst+1) < 2^31) :
    (plain m f base s (.localGet i)).run b =
      .ok (.i64 :: s, {b with
        slots := max b.slots (dst+1)
        code := (pushLocal i dst).foldl ByteArray.push b.code}) := by
  obtain ⟨idx, _⟩ := List.getElem?_eq_some_iff.mp valid
  have below : i+1 ≤ dst+1 := by omega
  have lim : 8*(i+1) < 2147483648 := by omega
  change 8 * (dst+1) < 2147483648 at fits
  have keep : narrow .i64 = pure () := rfl
  simp [plain, valid, atDst, keep, loadA, saveA, raw, slot, StateT.run, StateT.bind,
    StateT.pure, bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    Except.bind, Except.pure, fits, lim, pushLocal, List.foldl_append, Nat.max_assoc,
    Nat.max_eq_right below]

theorem emit_literal (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) (b : Builder) (x : UInt64)
    {dst : Nat} (atDst : f.locals.length + s.length = dst) (fits : 8 * (dst+1) < 2^31) :
    (plain m f base s (.constI64 x)).run b =
      .ok (.i64 :: s, {b with
        slots := max b.slots (dst+1)
        code := (pushLiteral x dst).foldl ByteArray.push b.code}) := by
  change 8 * (dst+1) < 2147483648 at fits
  simp [plain, atDst, constant, saveA, raw, slot, StateT.run, StateT.bind,
    StateT.pure, bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    Except.bind, Except.pure, fits, pushLiteral, List.foldl_append]

#print axioms plain_cons
#print axioms emit_local
#print axioms emit_literal

def straight : Wasm.Instruction → Bool
  | .unreachable | .ret | .br _ | .br_if _ | .block .. | .loop .. | .iff .. => false
  | _ => true

abbrev State := Option (Option Stack) × Stack

theorem forIn_plain (m : Wasm.Module) (f : Frame) (base : Nat) (s : Stack) (p : Wasm.Program)
    (step : Wasm.Instruction → State → Build (ForInStep State))
    (finish : State → Build (Option Stack))
    (h : ∀ i ∈ p, ∀ st, step i (none, st) = do
      let t ← plain m f base st i
      pure (.yield (none, t)))
    (done : ∀ st, finish (none, st) = pure (some st)) :
    (forIn p (none, s) step >>= finish) = plainList m f base s p := by
  induction p generalizing s with
  | nil => simp only [List.forIn_nil, pure_bind, plainList, done]
  | cons i p ih =>
    have next := ih (h := fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.forIn_cons, h i List.mem_cons_self, bind_assoc, pure_bind, plainList, next]

/-- The actual iterative compiler uses plain instructions throughout any
straight-line region, including in the presence of enclosing labels. -/
theorem sequence_plain (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (s : Stack) (p : Wasm.Program) (ok : ∀ i ∈ p, straight i = true) :
    Native.sequence m f (depth+1) targets s p = plainList m f s.length s p := by
  rw [Native.sequence.eq_2]
  refine forIn_plain m f s.length s p _ _ ?_ ?_
  · intro i mem st
    have valid := ok i mem
    cases i <;> first | rfl | contradiction
  · intro st
    rfl

#print axioms sequence_plain

end LeanExe.X86.Slot
