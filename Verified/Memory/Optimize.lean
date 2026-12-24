module

public import LeanExe.Optimization.Pass
public import Verified.Compile
public import Verified.RuntimeFacts
public import Verified.Memory.LiteralGet
public import Verified.Memory.Match

@[expose] public section

/-! Opt-in, whole-function elimination of the temporary in a literal byte lookup.
The consumer must respect LeanExe's value and ownership interface. Allocator
statistics, scratch bytes, and the result of running out of space can change. -/

namespace Verified.Memory

open Wasm LeanExe.ProofKit

/-- Use the compiler itself as the recognizer's reference, including its choice of
locals, live sets, copy loop, bounds test and final release. Only the literal's
absolute address and contents matter, so a singleton pool suffices here. -/
def lookupExpr (bytes : Bytes.Literal) : Expr [] [.word] .word :=
  .letE (.bytesLiteral bytes) (.bytesGet .here (.var (.there .here)))

def original (entry base : Nat) (bytes : Bytes.Literal) : Wasm.Function :=
  bodyFunction [.borrowed] (lookupExpr bytes) false entry ⟨base, [bytes]⟩

def replacement (entry base : Nat) (bytes : Bytes.Literal) : Wasm.Function :=
  { params := [.i64], results := [.i64], typeIdx := some entry
    body := directGet (UInt64.ofNat base) (UInt64.ofNat bytes.length) 0 }

/-- Check the contiguous active segments emitted by compileWith. The final
segment must contain the complete read range. Do all interval arithmetic in Nat
and check the length before constructing a slice. -/
def staticBytes (m : Module) (base count : Nat) : Except String Bytes.Literal := do
  let some mem := m.memory | throw "missing memory"
  let some pool := mem.data.getLast? | throw "missing static segment"
  let mut next := 4096
  for seg in mem.data do
    unless seg.memIdx == 0 && seg.offset.map UInt32.toNat == some next &&
        seg.offsetType.isNone && !seg.offsetExprPresent && seg.offsetExpr.isEmpty do
      throw "expected contiguous active data starting at 4096"
    next := next + seg.bytes.length
  let some start := pool.offset | throw "missing literal offset"
  unless 0 < count ∧ start.toNat ≤ base ∧ base + count ≤ next do
    throw "literal outside the final static segment"
  let top := 8 * ((next + 7) / 8)
  unless top ≤ mem.pagesMin.toNat * 65536 ∧ top < 2 ^ 32 do
    throw "static data does not fit initial memory32"
  let init := m.globals.map fun g =>
    match g.init with
    | .i64 value => if g.isMut then some value.toNat else none
    | _ => none
  unless init == [some top, some 0, some 0, some 0] do
    throw "unexpected initial allocator globals"
  return (pool.bytes.drop (base - start.toNat)).take count

/-- Evidence about the specific module being changed. Static memory contents
at a call are a separate premise, just as for the compiler's literal pool. -/
structure Plan (m : Module) (entry : Nat) where
  base : Nat
  bytes : Bytes.Literal
  user : 2 ≤ entry
  runtime : Runtime m
  stored : staticBytes m base bytes.length = .ok bytes
  source : m.funcs[entry]? = some (original entry base bytes)

def Plan.output {m : Module} {entry : Nat} (p : Plan m entry) : Module :=
  { m with funcs := m.funcs.set entry (replacement entry p.base p.bytes) }

/-- The changed body implements the denotation of the matched expression and
passes the unchanged store to an arbitrary continuation. -/
theorem Plan.wp_body {m : Module} {entry : Nat} (p : Plan m entry)
    {host : HostEnv Unit} {store : Store Unit} {s : Locals} {index : UInt64}
    {rest : Program} {Q : Assertion Unit}
    (hAt : Bytes.At store.mem (UInt64.ofNat p.base) p.bytes.value)
    (hIndex : s.get 0 = some (.i64 index))
    (hNext : wp p.output rest Q store { s with values :=
      .i64 ((lookupExpr p.bytes).denote .nil (.cons index .nil)) :: s.values } host) :
    wp p.output ((replacement entry p.base p.bytes).body ++ rest) Q store s host := by
  have hSize : p.bytes.value.data.size = p.bytes.length := by
    simp [Bytes.Literal.value, ByteArray.size]
  have hLength : (UInt64.ofNat p.bytes.length).toNat = p.bytes.value.data.size := by
    have := hAt.address
    rw [hSize, UInt64.toNat_ofNat_of_lt' (by change p.bytes.length < 2 ^ 64; omega)]
  exact wp_directGet hAt hLength hIndex hNext

def requireFunction (m : Module) (i : Nat) (expected : Wasm.Function) :
    Except String (PLift (m.funcs[i]? = some expected)) :=
  match m.funcs[i]? with
  | none => .error s!"missing function {i}"
  | some actual => do
    let signature : FuncType := { params := expected.params, results := expected.results }
    unless m.types[i]? == some signature do
      throw s!"unexpected signature at type index {i}"
    match matchFunction actual expected with
    | none => .error s!"function {i} does not match the expected compiler output"
    | some same => .ok ⟨congrArg some same.down⟩

def checkRuntime (m : Module) : Except String (PLift (Runtime m)) := do
  unless m.importedGlobals.isEmpty && m.importedTables.isEmpty && m.importedMemories.isEmpty &&
      m.importedTags.isEmpty && m.extraMemories.isEmpty && m.startFunc.isNone do
    throw "expected the pure compiler profile"
  if h : m.imports = [] ∧ m.memIs64 = false then
    let alloc ← requireFunction m 0 (LeanExe.Runtime.allocFunction 0)
    let release ← requireFunction m 1 (LeanExe.Runtime.releaseFunction 1)
    return ⟨⟨h.1, h.2, alloc.down, release.down⟩⟩
  else throw "expected a pure LeanExe memory32 module before relocation"

/-- Only the first constants are hints. No change is made without the match of
the complete regenerated function and both runtime functions. -/
def plan (m : Module) (entry : Nat) : Except String (Plan m entry) := do
  if h : 2 ≤ entry then
    let rt ← checkRuntime m
    let some f := m.funcs[entry]? | throw s!"missing function {entry}"
    let .constI64 root :: .localSet _ :: .constI64 length :: _ := f.body
      | throw "expected a materialized literal at function entry"
    match stored : staticBytes m root.toNat length.toNat with
    | .error message => throw message
    | .ok bytes =>
      if size : bytes.length = length.toNat then
        let same ← requireFunction m entry (original entry root.toNat bytes)
        return ⟨root.toNat, bytes, h, rt.down, by rw [size]; exact stored, same.down⟩
      else throw "truncated literal"
  else throw "cannot rewrite a runtime function"

/-- Keep the matched function and pool slice available to subsequent proofs. -/
def LookupEntry (entry : Nat) (m target : Module) : Prop :=
  ∃ p : Plan m entry, target = p.output

def lookupPass (entry : Nat) : LeanExe.Optimization.Pass (LookupEntry entry) where
  apply m := do
    let p ← plan m entry
    return ⟨p.output, p, rfl⟩

def optimize (m : Module) (entry : Nat) : Except String Module :=
  (lookupPass entry).run m

end Verified.Memory
