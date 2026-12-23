module

public import DirectX86.RecordFile
public import DirectX86.PlainList

/-! Execute the stack compiler on the actual five-instruction prefix
from the record branch. The prefix neither reads nor creates labels. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Native

def addressBytes : List UInt8 :=
  inputs.map UInt8.ofBitVec ++ (block .mul 14 ++ block .add 13)

theorem bytes_eq : addressBytes =
    pushLocal 3 13 ++ pushLocal 9 14 ++ pushLiteral 8 15 ++ block .mul 14 ++ block .add 13 := by
  decide +kernel

theorem straight_address : ∀ i ∈ addressProgram, straight i = true := by
  simp [addressProgram, straight]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 460000 in
theorem lower_address (m : Wasm.Module) (f : Frame)
    (shape : f.locals = List.replicate 13 .i64)
    (b : Builder) (depth : Nat) (targets : List Target) :
    (Native.sequence m f (depth + 1) targets [] addressProgram).run b =
      .ok (some [.i64], {b with
        slots := max b.slots 16
        code := addressBytes.foldl ByteArray.push b.code}) := by
  have obj : f.locals[3]? = some .i64 := by rw [shape]; rfl
  have idx : f.locals[9]? = some .i64 := by rw [shape]; rfl
  rw [sequence_plain m f depth targets [] addressProgram straight_address]
  change (plainList m f 0 [] [.localGet 3, .localGet 9, .constI64 8, source .mul, source .add]).run b = _
  rw [plain_cons _ (emit_local m f 0 [] b (dst := 13) obj (by rw [shape]; rfl) (by decide))]
  rw [plain_cons _ (emit_local m f 0 [.i64] _ (dst := 14) idx (by rw [shape]; rfl) (by decide))]
  rw [plain_cons _ (emit_literal m f 0 [.i64, .i64] _ 8 (dst := 15) (by rw [shape]; rfl) (by decide))]
  rw [plain_cons _ (emit .mul m f 0 [.i64] _ (by decide) (pos := 14) (by rw [shape]; rfl) (by decide))]
  rw [plain_cons _ (emit .add m f 0 [] _ (by decide) (pos := 13) (by rw [shape]; rfl) (by decide))]
  simp only [plainList, StateT.run_pure, Nat.max_assoc, bytes_eq, List.foldl_append]
  rfl

#print axioms lower_address

open LeanExe.X86.Link

def emittedAt (o e : Disk) (start : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some code => e.agrees (code+start) 105 addressBytes.toByteArray

/-- The code used in Child is exactly what the stack compiler emits
for this prefix, with the locals declared by the source function. -/
def LoweredChild (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start : Nat) : Prop :=
  Child src m o e start ∧
  ∃ code, locate o e .code = some code ∧
    addressBytes = e.bytes (code+start) 105 ∧
    (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some (List.replicate 13 .i64) ∧
    ∀ (f : Frame) (b : Builder) (depth : Nat) (targets : List Target),
      (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some f.locals →
      (Native.sequence m f (depth+1) targets [] addressProgram).run b =
        .ok (some [.i64], {b with
          slots := max b.slots 16
          code := (e.bytes (code+start) 105).foldl ByteArray.push b.code})

theorem lowered_child {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start : Nat}
    (exec : Child src m o e start)
    (shape : (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some (List.replicate 13 .i64))
    (bytes : emittedAt o e start = true) : LoweredChild src m o e start := by
  unfold emittedAt at bytes
  split at bytes
  · contradiction
  next code found =>
    have same := Disk.agrees_bytes bytes
    rw [List.toList_data_toByteArray] at same
    refine ⟨exec, code, found, same, shape, fun f b depth targets locals => ?_⟩
    rw [← same]
    exact lower_address m f (Option.some.inj (locals.symm.trans shape)) b depth targets

#print axioms lowered_child

end LeanExe.X86.Slot
