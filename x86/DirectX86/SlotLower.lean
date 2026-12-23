module

public import DirectX86.SlotProof

/-! Relate the actual stack compiler's state transition to a fetched
four-instruction computation. The surrounding function and the local
and operand-stack prefixes are arbitrary. -/

@[expose] public section

open X86 X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Native

theorem plain_eq (op : BinOp) (m : Wasm.Module) (f : Frame) (base : Nat) (stack : Stack) :
    plain m f base stack (source op) = numeric f base stack (alu64 op) := by
  cases op <;> rfl

theorem emitPair (bs : List UInt8) (f : Frame) (base : Nat) (tail : Stack)
    (b : Builder) (above : base ≤ tail.length) {pos : Nat}
    (atPos : f.locals.length + tail.length = pos) (fits : 8 * (pos+2) < 2^31) :
    (numeric f base (.i64 :: .i64 :: tail) (bin .i64 .i64 bs)).run b =
      .ok (.i64 :: tail, { b with
        slots := max b.slots (pos + 2)
        code := (pairBytes bs pos).foldl ByteArray.push b.code }) := by
  have fits' : 8 * (pos+1) < 2^31 := by omega
  have sameType : (Wasm.ValueType.i64 == Wasm.ValueType.i64) = true := rfl
  change 8 * (pos+2) < 2147483648 at fits
  change 8 * (pos+1) < 2147483648 at fits'
  simp [numeric, bin, consume, above, atPos, loadA, loadC, saveA, raw, TextBuffer.append_bytes, slot,
    StateT.run, StateT.bind, StateT.pure, bind, pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure, sameType,
    fits, fits', pairBytes, List.foldl_append]

theorem emit (op : BinOp) (m : Wasm.Module) (f : Frame) (base : Nat) (tail : Stack)
    (b : Builder) (above : base ≤ tail.length) {pos : Nat}
    (atPos : f.locals.length + tail.length = pos) (fits : 8 * (pos+2) < 2^31) :
    (plain m f base (.i64 :: .i64 :: tail) (source op)).run b =
      .ok (.i64 :: tail, { b with
        slots := max b.slots (pos + 2)
        code := (block op pos).foldl ByteArray.push b.code }) := by
  rw [plain_eq]
  exact emitPair (binaryBytes op) f base tail b above atPos fits

/-- The output bytes also determine the source transition and the
native continuation for every pair of operand words. -/
def Implements (op : BinOp) (pos : Nat) (bytes : List UInt8) : Prop :=
  (∀ (m : Wasm.Module) (f : Frame) (base : Nat) (tail : Stack) (b : Builder),
    base ≤ tail.length → f.locals.length + tail.length = pos →
    (plain m f base (.i64 :: .i64 :: tail) (source op)).run b =
      .ok (.i64 :: tail, { b with
        slots := max b.slots (pos + 2)
        code := bytes.foldl ByteArray.push b.code })) ∧
  ∀ lhs rhs, ∃ y, Computes pos (bytes.map UInt8.toBitVec) lhs rhs y ∧
    ∀ {α : Type} (fuel : Nat) (m : Wasm.Module) (st : Wasm.Store α)
      (env : Wasm.HostEnv α) (ps ls rest : List Wasm.Value),
      Wasm.execOne (fuel+1) m st ⟨ps, ls, .i64 rhs :: .i64 lhs :: rest⟩ (source op) env =
        .Fallthrough st ⟨ps, ls, .i64 y :: rest⟩

theorem implements {op : BinOp} {pos : Nat} (h : verified op pos = true) :
    Implements op pos (block op pos) := by
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun m f base tail b above atPos => emit op m f base tail b above atPos h.1,
    fun lhs rhs => ⟨_, computes h.2 lhs rhs, fun fuel m st env ps ls rest =>
      source_step op lhs rhs fuel m st env ps ls rest⟩⟩

theorem initial (op : BinOp) : Implements op 0 (block op 0) := by
  apply implements
  cases op <;> decide +kernel

#print axioms implements
#print axioms initial

end LeanExe.X86.Slot
