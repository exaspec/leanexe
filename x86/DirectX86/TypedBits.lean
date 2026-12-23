module

public import DirectX86.TypedRead

/-! The four Wasm reinterpretations copy the entire operand slot. They
neither use the floating-point unit nor change a NaN payload. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

inductive Retag where
  | toF32 | toF64 | toI32 | toI64

namespace Retag

def op : Retag → Instruction
  | .toF32 => .f32ReinterpretI32
  | .toF64 => .f64ReinterpretI64
  | .toI32 => .i32ReinterpretF32
  | .toI64 => .i64ReinterpretF64

def src : Retag → ValueType
  | .toF32 => .i32
  | .toF64 => .i64
  | .toI32 => .f32
  | .toI64 => .f64

def dst : Retag → ValueType
  | .toF32 => .f32
  | .toF64 => .f64
  | .toI32 => .i32
  | .toI64 => .i64

theorem packed (r : Retag) : Flat.One r.op := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => cases r <;> simp only [op, execOne.eq_def, Flat.values] <;> split <;> rfl

theorem encoded (r : Retag) {x v} (h : Encodes r.src x v) :
    Encodes r.dst x (decode r.dst x) := by
  cases r <;> cases h <;> simp [dst, decode, low32] <;> constructor

end Retag

theorem Span.retag {ps ts : List ValueType} {text : List Byte} {n off : Nat}
    (r : Retag) (room : ps.length+ts.length < n)
    (ok : checkFill text off (ps.length+ts.length) (.localWord (ps.length+ts.length)) = true) :
    Span text ps n off (off+16) (r.src :: ts) (r.dst :: ts) [r.op] ts.length 0 := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | cons top tail =>
    refine ⟨ws, _, .cons (r.encoded top) tail, Holds.change tail.length.ge, ?_,
      fun start => extendSlot start room ok⟩
    intro α fuel m st host
    rw [← top.read]
    cases r <;> rw [execOne.eq_def] <;> rfl

#print axioms Span.retag

end LeanExe.X86.Native.Typed
