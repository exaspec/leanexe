module

public import DirectX86.TypedCompare
public import DirectX86.TypedSign

/-! Executable recovery of the type stack and PC at each instruction. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

structure Plan (text : List Byte) (ps : List ValueType) (n off : Nat) (ts : List ValueType)
    (p : Program) where
  last : Nat
  out : List ValueType
  proof : Span text ps n off last ts out p

variable (text : List Byte) (ps : List ValueType) (n off : Nat)

def push (ts : List ValueType) {t x v} (enc : Encodes t x v) :
    Option (Plan text ps n off ts [literal v]) :=
  let i := ps.length+ts.length
  if h : i < n ∧ checkFill text off i (.literal x) then
    some ⟨_, _, Span.constant enc h.1 h.2⟩
  else none

def linear : (op : Linear.Op) → (ts : List ValueType) →
    Option (Plan text ps n off ts [op.instr])
  | .nop, _ => some ⟨_, _, Span.nop⟩
  | .drop, _ :: _ => some ⟨_, _, Span.drop⟩
  | .lit x, ts => push text ps n off ts (.i64 x)
  | .read i, ts => do
    let ⟨t, atI⟩ ← (ps[i]?).attach
    let j := ps.length+ts.length
    if h : scalar t ∧ j < n ∧ readOK text off i j t then
      return ⟨_, _, Span.get atI h.1 h.2.1 h.2.2⟩
    else none
  | .write tee i, t :: ts =>
    let j := ps.length+ts.length
    if h : ps[i]? = some t ∧ j < n ∧ checkFill text off i (.localWord j) then
      some ⟨_, _, Span.write tee h.1 h.2.1 h.2.2⟩
    else none
  | .bin s, .i64 :: .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ verified s i ∧ sliceOK text off (Slot.block s i) then
      some ⟨_, _, Span.binary s h.1 h.2.1 h.2.2⟩
    else none
  | .shift s, .i64 :: .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ s.checked i ∧ sliceOK text off (pairBytes s.bytes i) then
      some ⟨_, _, Span.shift s h.1 h.2.1 h.2.2⟩
    else none
  | _, _ => none

def compare : (c : Condition) → (ts : List ValueType) → Option (Plan text ps n off ts [c.op])
  | .zero, .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ Condition.zero.check text off i then
      some ⟨_, _, Span.zero h.1 h.2⟩
    else none
  | .binary r, .i64 :: .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ (Condition.binary r).check text off i then
      some ⟨_, _, Span.compare r h.1 h.2⟩
    else none
  | _, _ => none

def narrow (s : Narrow) : (ts : List ValueType) → Option (Plan text ps n off ts [s.op])
  | .i32 :: .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ s.checked i ∧ sliceOK text off (pairBytes s.bytes i) then
      some ⟨_, _, Span.narrow s h.1 h.2.1 h.2.2⟩
    else none
  | _ => none

def compare32 (r : Compare32) : (ts : List ValueType) → Option (Plan text ps n off ts [r.op])
  | .i32 :: .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ compareCode text off i r.cond then
      some ⟨_, _, Span.compare32 r h.1 h.2⟩
    else none
  | _ => none

def one : (op : Instruction) → (ts : List ValueType) → Option (Plan text ps n off ts [op])
  | .const x, ts => push text ps n off ts (.i32 x)
  | .f32Const x, ts => push text ps n off ts (.f32 x)
  | .f64Const x, ts => push text ps n off ts (.f64 x)
  | .add, ts => narrow text ps n off .add ts
  | .and, ts => narrow text ps n off .and ts
  | .eq, ts => compare32 text ps n off .eq ts
  | .ltU, ts => compare32 text ps n off .lt ts
  | .gtU, ts => compare32 text ps n off .gt ts
  | .leU, ts => compare32 text ps n off .le ts
  | .geU, ts => compare32 text ps n off .ge ts
  | .eqz, .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ Condition.zero.check text off i then
      some ⟨_, _, Span.zero32 h.1 h.2⟩
    else none
  | .extend8S, .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ unaryOK text off i i 3 signByte then
      some ⟨_, _, Span.sign h.1 h.2⟩
    else none
  | .wrapI64, .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ castOK text off i i then some ⟨_, _, Span.wrap h.1 h.2⟩ else none
  | .extendUI32, .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ checkFill text off i (.localWord i) then some ⟨_, _, Span.extend h.1 h.2⟩ else none
  | op, ts =>
    match found : Linear.parse op with
    | some s => Linear.parsed found ▸ linear text ps n off s ts
    | none => do
      let ⟨r, eq⟩ ← Condition.read op
      return eq.symm ▸ (← compare text ps n off r ts)

def check (text : List Byte) (ps : List ValueType) (n : Nat) :
    (p : Program) → (ts : List ValueType) → (off : Nat) → Option (Plan text ps n off ts p)
  | [], _, _ => some ⟨_, _, Span.empty⟩
  | op :: p, ts, off => do
    let head ← one text ps n off op ts
    let tail ← check text ps n p head.out head.last
    return ⟨_, _, Span.append head.proof tail.proof⟩

#print axioms one
#print axioms check

end LeanExe.X86.Native.Typed
