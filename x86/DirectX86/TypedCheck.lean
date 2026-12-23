module

public import DirectX86.TypedPacked
public import DirectX86.TypedAbs
public import DirectX86.TypedScope

/-! Executable recovery of the type stack and PC at each instruction. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

structure Plan (text : List Byte) (ps : List ValueType) (n off : Nat) (ts : List ValueType)
    (p : Program) where
  last : Nat
  out : List ValueType
  floor : Nat
  depth : Nat
  proof : Span text ps n off last ts out p floor depth
  packed : Flat.Uniform p

def Plan.single {text : List Byte} {ps ts out : List ValueType} {n off last f d : Nat}
    {op : Instruction} (proof : Span text ps n off last ts out [op] f d) (packed : Flat.One op) :
    Plan text ps n off ts [op] := ⟨_, _, _, _, proof, Flat.cons packed Flat.empty⟩

variable (text : List Byte) (ps : List ValueType) (n off : Nat)

def push (ts : List ValueType) {t x v} (enc : Encodes t x v) :
    Option (Plan text ps n off ts [literal v]) :=
  let i := ps.length+ts.length
  if h : i < n ∧ checkFill text off i (.literal x) then
    some (.single (f := ts.length) (d := 0) (Span.constant enc h.1 h.2) (literal_one enc))
  else none

def linear : (op : Linear.Op) → (ts : List ValueType) →
    Option (Plan text ps n off ts [op.instr])
  | .nop, ts => some (.single (f := ts.length) (d := 0) (Span.nop) (Flat.linearOp .nop))
  | .drop, _ :: ts => some (.single (f := ts.length) (d := 0) (Span.drop) (Flat.linearOp .drop))
  | .lit x, ts => push text ps n off ts (.i64 x)
  | .read i, ts => do
    let ⟨t, atI⟩ ← (ps[i]?).attach
    let j := ps.length+ts.length
    if h : scalar t ∧ j < n ∧ readOK text off i j t then
      return .single (f := ts.length) (d := 0) (Span.get atI h.1 h.2.1 h.2.2) (Flat.localRead i)
    else none
  | .write tee i, t :: ts =>
    let j := ps.length+ts.length
    if h : ps[i]? = some t ∧ j < n ∧ checkFill text off i (.localWord j) then
      some (.single (f := ts.length) (d := 0) (Span.write tee h.1 h.2.1 h.2.2) (Flat.localWrite i tee))
    else none
  | .bin s, .i64 :: .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ verified s i ∧ sliceOK text off (Slot.block s i) then
      some (.single (f := ts.length) (d := 0) (Span.binary s h.1 h.2.1 h.2.2) (Flat.linearOp (.bin s)))
    else none
  | .shift s, .i64 :: .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ s.checked i ∧ sliceOK text off (pairBytes s.bytes i) then
      some (.single (f := ts.length) (d := 0) (Span.shift s h.1 h.2.1 h.2.2) (Flat.linearOp (.shift s)))
    else none
  | _, _ => none

def compare : (c : Condition) → (ts : List ValueType) → Option (Plan text ps n off ts [c.op])
  | .zero, .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ Condition.zero.check text off i then
      some (.single (f := ts.length) (d := 0) (Span.zero h.1 h.2) (Flat.predicate .zero))
    else none
  | .binary r, .i64 :: .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ (Condition.binary r).check text off i then
      some (.single (f := ts.length) (d := 0) (Span.compare r h.1 h.2) (Flat.predicate (.binary r)))
    else none
  | _, _ => none

def narrow (s : Narrow) : (ts : List ValueType) → Option (Plan text ps n off ts [s.op])
  | .i32 :: .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ s.checked i ∧ sliceOK text off (pairBytes s.bytes i) then
      some (.single (f := ts.length) (d := 0) (Span.narrow s h.1 h.2.1 h.2.2) (narrow_one s))
    else none
  | _ => none

def compare32 (r : Compare32) : (ts : List ValueType) → Option (Plan text ps n off ts [r.op])
  | .i32 :: .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i+1 < n ∧ compareCode text off i r.cond then
      some (.single (f := ts.length) (d := 0) (Span.compare32 r h.1 h.2) (compare_one r))
    else none
  | _ => none

def retag (r : Retag) : (ts : List ValueType) → Option (Plan text ps n off ts [r.op])
  | t :: ts =>
    let i := ps.length+ts.length
    if ok : t = r.src ∧ i < n ∧ checkFill text off i (.localWord i) then
      some (by
        rw [ok.1]
        exact .single (f := ts.length) (d := 0) (Span.retag r ok.2.1 ok.2.2) r.packed)
    else none
  | _ => none

def one : (op : Instruction) → (ts : List ValueType) → Option (Plan text ps n off ts [op])
  | .const x, ts => push text ps n off ts (.i32 x)
  | .f32Const x, ts => push text ps n off ts (.f32 x)
  | .f64Const x, ts => push text ps n off ts (.f64 x)
  | .i32ReinterpretF32, ts => retag text ps n off .toI32 ts
  | .i64ReinterpretF64, ts => retag text ps n off .toI64 ts
  | .f32ReinterpretI32, ts => retag text ps n off .toF32 ts
  | .f64ReinterpretI64, ts => retag text ps n off .toF64 ts
  | .f32Abs, .f32 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ unaryOK text off i i 5 abs32 then
      some (.single (f := ts.length) (d := 0) (Span.abs32 h.1 h.2) abs32_one)
    else none
  | .f64Abs, .f64 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ unaryOK text off i i 5 abs64 then
      some (.single (f := ts.length) (d := 0) (Span.abs64 h.1 h.2) abs64_one)
    else none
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
      some (.single (f := ts.length) (d := 0) (Span.zero32 h.1 h.2) (zero_one))
    else none
  | .extend8S, .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ unaryOK text off i i 3 signByte then
      some (.single (f := ts.length) (d := 0) (Span.sign h.1 h.2) (sign_one))
    else none
  | .wrapI64, .i64 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ castOK text off i i then some (.single (f := ts.length) (d := 0) (Span.wrap h.1 h.2) (wrap_one)) else none
  | .extendUI32, .i32 :: ts =>
    let i := ps.length+ts.length
    if h : i < n ∧ checkFill text off i (.localWord i) then some (.single (f := ts.length) (d := 0) (Span.extend h.1 h.2) (Flat.extendUI32)) else none
  | op, ts =>
    match found : Linear.parse op with
    | some s => Linear.parsed found ▸ linear text ps n off s ts
    | none => do
      let ⟨r, eq⟩ ← Condition.read op
      return eq.symm ▸ (← compare text ps n off r ts)

def series (text : List Byte) (ps : List ValueType) (n : Nat)
    (step : (off : Nat) → (op : Instruction) → (ts : List ValueType) →
      Option (Plan text ps n off ts [op])) :
    (p : Program) → (ts : List ValueType) → (off : Nat) → Option (Plan text ps n off ts p)
  | [], ts, off => some ⟨off, ts, ts.length, 0, Span.empty, Flat.empty⟩
  | op :: p, ts, off => do
    let head ← step off op ts
    let tail ← series text ps n step p head.out head.last
    return ⟨_, _, _, _, Span.append head.proof tail.proof, Flat.append head.packed tail.packed⟩

def Plan.scope {text : List Byte} {ps ts : List ValueType} {n off : Nat} {p : Program}
    (loop : Bool) (ra : Nat) (rs : List ValueType) (s : Plan text ps n off ts p) :
    Option (Plan text ps n off ts
      [if loop then .loop 0 ra p [] rs else .block 0 ra p [] rs]) :=
  if ok : ra = rs.length ∧ s.out = rs.reverse ++ ts ∧ ts.length ≤ s.floor then
    let size : s.out.length = ra+ts.length := by simp [ok.1, ok.2.1]
    let flat : Flat.One (if loop then .loop 0 ra p [] rs else .block 0 ra p [] rs) := by
      split
      · exact Flat.loop s.packed
      · exact Flat.block s.packed
    some (.single (Span.scope s.proof ok.2.2 size loop rs) flat)
  else none

def Plan.fork {text : List Byte} {ps ts : List ValueType} {n off : Nat} {p q : Program}
    (ra : Nat) (rs : List ValueType) (a : Plan text ps n (off+16) ts p)
    (b : Plan text ps n (a.last+5) ts q) :
    Option (Plan text ps n off (.i32 :: ts) [.iff 0 ra p q [] rs]) :=
  let slot := ps.length+ts.length
  if ok : ra = rs.length ∧ a.out = rs.reverse ++ ts ∧ b.out = a.out ∧
      ts.length ≤ a.floor ∧ ts.length ≤ b.floor ∧ slot < n ∧
      testOK text off slot (a.last+5) ∧ jmpOK text a.last b.last then
    let size : a.out.length = ra+ts.length := by simp [ok.1, ok.2.1]
    let right : Span text ps n (a.last+5) b.last ts a.out q b.floor b.depth := by
      rw [← ok.2.2.1]
      exact b.proof
    some (.single (Span.fork a.proof right ok.2.2.2.1 ok.2.2.2.2.1 size
      ok.2.2.2.2.2.1 ok.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2 rs) (Flat.branch a.packed b.packed))
  else none

def choose (text : List Byte) (ps : List ValueType) (n : Nat) :
    Nat → (off : Nat) → (op : Instruction) → (ts : List ValueType) →
      Option (Plan text ps n off ts [op])
  | d+1, off, .iff 0 ra yes no [] rs, .i32 :: ts => do
    let a ← series text ps n (choose text ps n d) yes ts (off+16)
    let b ← series text ps n (choose text ps n d) no ts (a.last+5)
    Plan.fork ra rs a b
  | d+1, off, .block 0 ra p [] rs, ts => do
    let inner ← series text ps n (choose text ps n d) p ts off
    inner.scope false ra rs
  | d+1, off, .loop 0 ra p [] rs, ts => do
    let inner ← series text ps n (choose text ps n d) p ts off
    inner.scope true ra rs
  | _, off, op, ts => one text ps n off op ts

def check (text : List Byte) (ps : List ValueType) (n : Nat) :=
  series text ps n (choose text ps n 4096)

#print axioms one
#print axioms check

end LeanExe.X86.Native.Typed
