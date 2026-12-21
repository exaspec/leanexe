module

public import DirectX86.RangeSpan

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

namespace Stays

def ScalarOK (op : Scalar) := Stays body op.emit

theorem unary_t (src dst : ValueType) (bs : List UInt8) : ScalarOK (unary src dst bs) :=
  raw_t bs

theorem bin_t (src dst : ValueType) (bs : List UInt8) : ScalarOK (bin src dst bs) :=
  raw_t bs

theorem divide_t (l : Label) (rem : Bool) : ScalarOK (divide l rem) := by
  simp only [ScalarOK, divide]
  span_steps

theorem from_t (wide : Bool) : ScalarOK (FP.fromUnsigned wide) := by
  simp only [ScalarOK, FP.fromUnsigned]
  span_steps

theorem to_t (wide : Bool) : ScalarOK (FP.toUnsigned wide) := by
  simp only [ScalarOK, FP.toUnsigned]
  span_steps

theorem scalar_t {l : Label} {i : Instruction} {op : Scalar}
    (h : (integer l i).orElse (fun _ => floating i) = some op) : ScalarOK op := by
  cases eq : integer l i with
  | none =>
    rw [eq] at h
    change floating i = some op at h
    unfold floating at h
    split at h <;> cases h
    all_goals simp only [FP.comparison, FP.arithmetic, FP.sqrt, FP.toSigned, bin_t,
      unary_t, from_t, to_t]
  | some t =>
    rw [eq] at h
    cases h
    unfold integer at eq
    split at eq <;> cases eq
    all_goals simp only [zeroTest, compareWords, alu64, bin_t, unary_t, divide_t]

theorem consume_t (base : Nat) (s ts : Stack) : Stays body (consume base s ts) := by
  unfold consume
  span_steps

theorem numeric_t (f : Frame) (base : Nat) (s : Stack) (op : Scalar) (h : ScalarOK op) :
    Stays body (numeric f base s op) := by
  unfold numeric
  unfold ScalarOK at h
  with_reducible (repeat' first | apply consume_t | range_step | intro)

theorem memory_t (m : Module) (f : Frame) (base : Nat) (s : Stack)
    (off : UInt32) (w : UInt8) (write : Bool) :
    Stays body (memoryOp m f base s off w write) := by
  unfold memoryOp
  with_reducible (repeat' first | apply consume_t | apply access_t | range_step | intro)

theorem call_t (m : Module) (f : Frame) (base : Nat) (s : Stack) (i : Nat) :
    Stays body (call m f base s i) := by
  unfold call
  with_reducible (repeat' first | apply consume_t | apply invoke_t | range_step | intro)
  rename_i t z
  dsimp only
  cases Std.Stream.next? z with
  | none => exact ret _
  | some p =>
    rcases p with ⟨_,_⟩
    with_reducible (repeat' first | apply narrow_t | range_step | intro)

theorem plain_t (m : Module) (f : Frame) (base : Nat) (s : Stack) (i : Instruction) :
    Stays body (plain m f base s i) := by
  unfold plain
  split
  all_goals
    with_reducible (repeat' first
      | apply consume_t | apply narrow_t | apply global_t | apply pages_t
      | apply memory_t | apply call_t | range_step | (intro) | split)
  apply numeric_t
  apply scalar_t
  assumption

theorem branch_t (f : Frame) (base : Nat) (s : Stack) (t : Target) :
    Stays body (branch f base s t) := by
  unfold branch
  with_reducible (repeat' first | apply consume_t | range_step | intro)

theorem exit_t (f : Frame) (base : Nat) (s : Stack) (l : Label) :
    Stays body (exitIfZero f base s l) := by
  unfold exitIfZero
  with_reducible (repeat' first | apply consume_t | range_step | intro)

theorem end_t {pol : Policy} (es : Stack) (s : Option Stack) : Stays pol (checkEnd es s) := by
  unfold checkEnd
  span_steps

theorem block_t (pa ra : Nat) (ps rs : Stack) : Stays body (checkBlock pa ra ps rs) := by
  unfold checkBlock
  span_steps

theorem sequence_t (m : Module) (f : Frame) (d : Nat) (ls : List Target) (s : Stack)
    (p : Program) : Stays body (sequence m f d ls s p) := by
  induction d generalizing ls s p with
  | zero =>
    rw [sequence.eq_1]
    exact fail _
  | succ d ih =>
    rw [sequence.eq_2]
    span_steps
    all_goals dsimp only
    all_goals
      with_reducible (repeat' first
        | apply ih | apply branch_t | apply exit_t | apply end_t | apply block_t
        | apply fault_t | apply plain_t | span_step | (intro) | split)

end Stays

#print axioms Stays.sequence_t
#print axioms Stays.scalar_t

end LeanExe.X86.Native.Interval
