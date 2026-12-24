module

public import Verified.Memory.Close
public import Verified.Memory.Optimize

@[expose] public section

/-! A Wasm peephole for a counted sum of a cyclic byte literal. Check the
entire entry, including its register assignments, before changing it. A
successful rewrite replaces the temporary buffer by a word constant. -/

namespace Verified.Memory

open Wasm

namespace Pack

/-- The surrounding instructions are unchanged. Locals 1, 2 and 3 hold
the limit, loop index and accumulator. The hole must produce one word. -/
def sumBody (readByte : Program) : Program :=
  [.localGet 0, .localSet 1, .constI64 0, .localSet 3, .constI64 0, .localSet 2,
   .block 0 0 [.loop 0 0
     ([.localGet 2, .localGet 1, .geUI64, .br_if 1,
       .constI64 1, .eqzI64, .br_if 1, .localGet 3] ++ readByte ++
      [.addI64, .localSet 3, .localGet 2, .constI64 1, .addI64, .localSet 2, .br 0])],
   .localGet 3]

def function (index scratch : Nat) (readByte : Program) : Wasm.Function :=
  let slots := 3 + scratch
  { params := [.i64], results := [.i64], typeIdx := some index
    locals := List.replicate slots .i64 ++ List.replicate (slots + 1) .f64 ++
      List.replicate (slots + 1) .f32
    body := sumBody readByte }

def residue (length scratch : Nat) : Program :=
  [.localGet 2, .constI64 (UInt64.ofNat length)] ++ BinOp.rem.code scratch

/-- Match the materialization and the *last* use, including release.
The input operand stack contains the previous accumulator. -/
def before (index base : Nat) (bytes : Bytes.Literal) : Wasm.Function :=
  function index 6
    (Bytes.literalCode (UInt64.ofNat base) bytes 6 ++ [.localSet 5, .localSet 4] ++
     residue bytes.length 6 ++ [.localSet 6] ++ Bytes.getCode 4 5 6 ++ [.localGet 4, .call 1])

def word (bytes : Bytes.Literal) : UInt64 :=
  bytes.foldr (fun b w => (w <<< 8) ||| b.toUInt64) 0

/-- A nonempty literal of at most eight bytes fits in one word. The
remainder bounds the bit shift by 56. Two scratch locals hold the division
operands. There is no residual pointer, load or call. -/
def after (index : Nat) (bytes : Bytes.Literal) : Wasm.Function :=
  function index 2
    ([.constI64 (word bytes)] ++ residue bytes.length 4 ++
     [.constI64 8, .mulI64, .shrUI64, .constI64 255, .andI64])

/-- Extract hints only. The full comparison below checks every byte. -/
private def hints (body : Program) : Except String (Nat × Nat) := do
  let [.block _ _ [.loop _ _ inner _ _] _ _, .localGet _] := body.drop 6
    | throw "expected counted loop"
  let .constI64 root :: .localSet _ :: .constI64 length :: _ := inner.drop 8
    | throw "expected a literal in the loop"
  unless 0 < length.toNat ∧ length.toNat ≤ 8 do
    throw "expected a literal of one to eight bytes"
  return (root.toNat, length.toNat)

end Pack

/-- Specialize a named export in a pure, unrelocated LeanExe module. This
changes allocator observations. Require LeanExe's protected static data
and value interface, just as in `plan`. No example module is linked here. -/
def packLoop (m : Module) (name : String) : Except String Module := do
  let index ← exportIndex m name
  unless 2 ≤ index do throw "expected a user function"
  let _ ← checkRuntime m
  let some f := m.funcs[index]? | throw "missing function"
  let (base, length) ← Pack.hints f.body
  let bytes ← staticBytes m base length
  let _ ← requireFunction m index (Pack.before index base bytes)
  let out := { m with funcs := m.funcs.set index (Pack.after index bytes) }
  closeExport out name

end Verified.Memory
