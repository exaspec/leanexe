module

public import DirectX86.PackedFrame

@[expose] public section

namespace LeanExe.X86.Native.Packed
open Wasm

def Regular (op : Scalar) := Same op.emit op.emit

theorem unary_same (src dst : ValueType) (bs : List UInt8) : Regular (unary src dst bs) :=
  raw_same bs

theorem bin_same (src dst : ValueType) (bs : List UInt8) : Regular (bin src dst bs) :=
  raw_same bs

theorem divide_same (l : Label) (rem : Bool) : Regular (divide l rem) := by
  simp only [Regular, divide]
  same_emit

theorem from_same (wide : Bool) : Regular (FP.fromUnsigned wide) := by
  simp only [Regular, FP.fromUnsigned]
  same_emit

theorem to_same (wide : Bool) : Regular (FP.toUnsigned wide) := by
  simp only [Regular, FP.toUnsigned]
  same_emit

theorem integer_same {l : Label} {i : Instruction} {op : Scalar} (h : integer l i = some op) :
    Regular op := by
  unfold integer at h
  split at h <;> cases h
  all_goals simp only [zeroTest, compareWords, alu64, bin_same, unary_same, divide_same]

theorem floating_same {i : Instruction} {op : Scalar} (h : floating i = some op) :
    Regular op := by
  unfold floating at h
  split at h <;> cases h
  all_goals simp only [FP.comparison, FP.arithmetic, FP.sqrt, FP.toSigned, bin_same, unary_same,
    from_same, to_same]

theorem scalar_same {l : Label} {i : Instruction} {op : Scalar}
    (h : (integer l i).orElse (fun _ => floating i) = some op) : Regular op := by
  cases eq : integer l i with
  | none => rw [eq] at h; exact floating_same h
  | some t =>
    rw [eq] at h
    cases h
    exact integer_same eq

theorem consume_same (base : Nat) (s ts : Stack) : Same (consume base s ts) (consume base s ts) := by
  unfold consume
  same_emit

theorem numeric_same (f : Frame) (base : Nat) (s : Stack) (op : Scalar) (h : Regular op) :
    Same (numeric f base s op) (numeric f base s op) := by
  unfold numeric
  unfold Regular at h
  with_reducible (repeat' first | apply consume_same | emit_step | intro)

theorem memory_same (m : Module) (f : Frame) (base : Nat) (s : Stack)
    (off : UInt32) (w : UInt8) (write : Bool) :
    Same (memoryOp m f base s off w write) (memoryOp m f base s off w write) := by
  unfold memoryOp
  with_reducible (repeat' first | apply consume_same | apply access_same | emit_step | intro)

theorem call_same (m : Module) (f : Frame) (base : Nat) (s : Stack) (i : Nat) :
    Same (call m f base s i) (call m f base s i) := by
  unfold call
  with_reducible (repeat' first
    | apply consume_same | apply invoke_same | emit_step | intro)
  rename_i t z
  dsimp only
  cases Std.Stream.next? z with
  | none => exact ret _
  | some p =>
    rcases p with ⟨_,_⟩
    with_reducible (repeat' first | apply narrow_same | emit_step | intro)

theorem plain_same (m : Module) (f : Frame) (base : Nat) (s : Stack) (i : Instruction) :
    Same (plain m f base s i) (plain m f base s i) := by
  unfold plain
  split
  all_goals
    with_reducible (repeat' first
      | apply consume_same | apply narrow_same | apply global_same | apply pages_same
      | apply memory_same | apply call_same | emit_step | (intro) | split)
  apply numeric_same
  apply scalar_same
  assumption

#print axioms plain_same
#print axioms scalar_same
#print axioms call_same

end LeanExe.X86.Native.Packed
