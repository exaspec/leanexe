module

public import DirectX86.Memory
public import DirectX86.Floating

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

abbrev Stack := List ValueType

structure Target where
  label : Label
  height : Nat
  carried : Stack

variable {B : Type} [TextBuffer B]

/-- The head is the top word. A construct cannot pop values belonging
to its caller, even if the types happen to match. -/
def consume (base : Nat) (stack required : Stack) : Emit B Stack := do
  let tail := stack.drop required.length
  unless stack.take required.length == required && base ≤ tail.length do
    throw s!"expected {repr required} at height {base} in {repr stack}"
  return tail

def signature (m : Module) (index : Nat) : Except String (Stack × Stack) := do
  if let some f := m.imports[index]? then return (f.params, f.results)
  let some f := m.funcs[index-m.imports.length]? | throw s!"unknown function {index}"
  return (f.params, f.results)

def call (m : Module) (f : Frame) (base : Nat) (stack : Stack) (index : Nat) : Emit B Stack := do
  let (ps, rs) ← signature m index
  let tail ← consume base stack ps.reverse
  let first := f.locals.length + tail.length
  invoke f index first (max ps.length rs.length)
  if index < m.imports.length then
    for t in rs, j in [:rs.length] do
      if t == .i32 || t == .f32 then
        loadA (first+j)
        narrow t
        saveA (first+j)
  return rs.reverse ++ tail

def numeric (f : Frame) (base : Nat) (stack : Stack) (op : Scalar) : Emit B Stack := do
  let tail ← consume base stack (if op.binary then [op.arg, op.arg] else [op.arg])
  let pos := f.locals.length + tail.length
  loadA pos
  if op.binary then loadC (pos+1)
  op.emit
  saveA pos
  return op.result :: tail

def memoryOp (m : Module) (f : Frame) (base : Nat) (stack : Stack) (off : UInt32)
    (width : UInt8) (write : Bool) : Emit B Stack := do
  if m.memory.isNone then throw "memory operation without memory"
  let t : ValueType := if width == 8 then .i64 else .i32
  let tail ← consume base stack (if write then [t,.i32] else [.i32])
  access f (f.locals.length + tail.length) off width write
  return if write then tail else t :: tail

def plain (m : Module) (f : Frame) (base : Nat) (stack : Stack) (i : Instruction) : Emit B Stack := do
  let first := f.locals.length
  let next := first + stack.length
  match i with
  | .nop => return stack
  | .drop =>
    unless base < stack.length do throw "empty stack at drop"
    return stack.tail
  | .const v => constant next v.toUInt64; return .i32 :: stack
  | .constI64 v => constant next v; return .i64 :: stack
  | .f32Const v => constant next v.toUInt64; return .f32 :: stack
  | .f64Const v => constant next v; return .f64 :: stack
  | .localGet k =>
    let some t := f.locals[k]? | throw s!"unknown local {k}"
    loadA k
    narrow t
    saveA next
    return t :: stack
  | .localSet k | .localTee k =>
    let some t := f.locals[k]? | throw s!"unknown local {k}"
    let tail ← consume base stack [t]
    moveSlot k (next-1)
    return if let .localSet _ := i then tail else stack
  | .globalGet k =>
    let some g := m.globals[k]? | throw s!"unknown global {k}"
    let t ← globalType g
    global k next false t
    return t :: stack
  | .globalSet k =>
    let some g := m.globals[k]? | throw s!"unknown global {k}"
    unless g.isMut do throw s!"immutable global {k}"
    let t ← globalType g
    let tail ← consume base stack [t]
    global k (next-1) true t
    return tail
  | .memorySize =>
    if m.memory.isNone then throw "memory.size without memory"
    pages next false
    return .i32 :: stack
  | .memoryGrow =>
    if m.memory.isNone then throw "memory.grow without memory"
    let _ ← consume base stack [.i32]
    pages (next-1) true
    return stack
  | .load8U off => memoryOp m f base stack off 1 false
  | .load32 off => memoryOp m f base stack off 4 false
  | .load64 off => memoryOp m f base stack off 8 false
  | .store8 off => memoryOp m f base stack off 1 true
  | .store32 off => memoryOp m f base stack off 4 true
  | .store64 off => memoryOp m f base stack off 8 true
  | .call k => call m f base stack k
  | _ =>
    let some op := (integer f.division i).orElse (fun _ => floating i)
      | throw s!"unsupported operation {repr i}"
    numeric f base stack op

end LeanExe.X86.Native
