module

public import Verified.Bytes.BuildCode
public import LeanExe.Optimization.DirectCalls

@[expose] public section

/-! Wasm edits for decimal line renderers. The two instruction templates
are candidates. Only the separately validated pass may publish them.
No compiler, demo definitions or reference modules are used here. -/

namespace Verified.Memory.LineCode

open Wasm

inductive Kind where
  | choice | histogram

def locals (inputs words : Nat) : List ValueType :=
  List.replicate words .i64 ++ List.replicate (inputs + words) .f64 ++
    List.replicate (inputs + words) .f32

/-- Counted loop with a limit in a local. The initial
index is zero. The caller supplies the limit and state. -/
def counted (index limit : Nat) (step : Program) : Program :=
  [.constI64 0, .localSet index, .block 0 0 [.loop 0 0
    ([.localGet index, .localGet limit, .geUI64, .br_if 1,
      .constI64 1, .eqzI64, .br_if 1] ++ step ++
     [.localGet index, .constI64 1, .addI64, .localSet index, .br 0])]]

/-- The writer's buffer travels as two words. A write past the length
keeps the same root and length. No retain, release, or copy. -/
def write (root index value : Nat) : Program :=
  [.localGet index, .localGet (root + 1), .ltUI64,
   .iff 0 0 [.localGet root, .localGet index, .addI64, .wrapI64,
     .localGet value, .wrapI64, .store8 0] [],
   .localGet root, .localGet (root + 1)]

def writer (slot count digit : Nat) : Wasm.Function :=
  { params := [.i64, .i64, .i64, .i64], results := [.i64, .i64]
    typeIdx := some slot, locals := locals 4 17
    body :=
      [.localGet 3, .call count, .localSet 4, .localGet 4, .localSet 7,
       .localGet 0, .localGet 1, .localSet 10, .localSet 9] ++
      counted 8 7
        ([.localGet 2, .localGet 8, .addI64, .localSet 11, .localGet 3, .localGet 4,
          .constI64 1, .subI64, .localGet 8, .subI64, .call digit, .localSet 12,
          .localGet 9, .localGet 10, .localSet 14, .localSet 13] ++
         write 13 11 12 ++ [.localSet 10, .localSet 9]) ++
      [.localGet 9, .localGet 10, .localSet 6, .localSet 5, .localGet 2, .localGet 4,
       .addI64, .localSet 7, .constI64 10, .localSet 8, .localGet 5, .localGet 6,
       .localSet 10, .localSet 9] ++ write 9 7 8 }

/-- Load a count from the borrowed input, with the demo's zero padding. -/
def readWord (index tmp : Nat) : Program :=
  [.localGet index, .localSet tmp, .localGet tmp, .localGet 0, .wrapI64, .load64 0,
   .ltUI64, .extendUI32, .localSet (tmp + 1), .localGet tmp, .localSet tmp,
   .localGet (tmp + 1), .wrapI64,
   .iff 0 1 [.localGet 0, .localGet tmp, .constI64 1, .addI64, .constI64 8,
     .mulI64, .addI64, .wrapI64, .load64 0] [.constI64 0] [] [.i64]]

/-- Local 1 is the output length, 5 the line count. The histogram used
to grow a word vector by pushing digits, so it needs a sizing pass. -/
def sizes (kind : Kind) (count size : Nat) : Program :=
  match kind with
  | .choice =>
    [.localGet 0, .call size, .localSet 1, .localGet 0, .wrapI64, .load64 0, .localSet 5]
  | .histogram =>
    [.constI64 10, .localSet 2, .constI64 0, .localSet 4] ++
    counted 3 2 ([.localGet 4] ++ readWord 3 5 ++
      [.call count, .addI64, .constI64 1, .addI64, .localSet 4]) ++
    [.localGet 4, .localSet 1, .constI64 10, .localSet 5]

/-- One iteration passes the moved buffer, the cursor and the value to
the specialized writer. Locals 7, 8 and 9 hold root, length and cursor. -/
def line (kind : Kind) (helper count : Nat) : Program :=
  let args : Program := [.localGet 7, .localGet 8, .localGet 9]
  let step := match kind with
    | .choice =>
      readWord 6 11 ++ [.localSet 10] ++ args ++
      [.localSet 13, .localSet 12, .localSet 11, .localGet 11, .localGet 12,
       .localGet 13, .localGet 10, .call helper, .localGet 13, .localGet 10]
    | .histogram =>
      args ++ [.localSet 12, .localSet 11, .localSet 10,
        .localGet 10, .localGet 11, .localGet 12] ++ readWord 6 13 ++
        [.call helper, .localGet 12] ++ readWord 6 13
  step ++ [.call count, .addI64, .constI64 1, .addI64, .localSet 9, .localSet 8, .localSet 7]

def renderer (kind : Kind) (entry helper count size : Nat) : Wasm.Function :=
  { params := [.i64], results := [.i64, .i64], typeIdx := some entry
    locals := locals 1 (match kind with | .choice => 21 | .histogram => 20)
    body := sizes kind count size ++ [.localGet 1, .localSet 6] ++
      Bytes.buildCode 6 7 8 [.constI64 0] ++
      [.constI64 0, .localSet 9, .localSet 8, .localSet 7] ++ counted 6 5 (line kind helper count) ++
      [.localGet 7, .localGet 8, .localGet 9, .localSet 4, .localSet 3, .localSet 2,
       .localGet 2, .localGet 3] }

def find (m : Module) (name : String) : Except String Nat :=
  match m.exports.filter (fun e => e.name == name) with
  | [e] => .ok e.funcIdx
  | _ => .error s!"expected one export named {name}"

/-- Choice already has a byte writer for putPicks. Exchange the two
writer slots, preserving both public signatures. Retarget the old user
of the byte writer as well as installing the new one. -/
def share (m : Module) (helper entry : Nat) (caller : Wasm.Function) : Except String Module := do
  let bytes ← find m "putLineBytes"
  let picks ← find m "putPicks"
  let some old := m.funcs[helper]? | throw "missing word writer"
  let some byteWriter := m.funcs[bytes]? | throw "missing byte writer"
  let some user := m.funcs[picks]? | throw "missing putPicks"
  let some wordsTy := m.types[helper]? | throw "missing word writer type"
  let some bytesTy := m.types[bytes]? | throw "missing byte writer type"
  let body := LeanExe.Optimization.mapDirectCalls (fun k => if k == bytes then helper else k) user.body
  let funcs := (m.funcs.set bytes { old with typeIdx := some bytes }).set helper
    { byteWriter with typeIdx := some helper }
  let types := (m.types.set helper bytesTy).set bytes wordsTy
  let exports := m.exports.map fun e =>
    if e.funcIdx == helper then { e with name := "putLineBytes" }
    else if e.funcIdx == bytes then { e with name := "putLine" }
    else e
  return { m with
    funcs := (funcs.set entry caller).set picks { user with body }
    types
    gcTypes := types.map fun t => { comp := .func t }
    exports }

/-- Reuse the byte writer if present. In Histogram the new writer
is private and the original public helper moves to the end. -/
def candidate (kind : Kind) (m : Module) : Except String Module := do
  let name := match kind with | .choice => "putLine" | .histogram => "appendLine"
  let helper ← find m name
  let entry ← find m "render"
  let count ← find m "digitCount"
  let digit ← find m "digitByte"
  if let .choice := kind then
    let size ← find m "textSize"
    return ← share m helper entry (renderer kind entry helper count size)
  let some old := m.funcs[helper]? | throw "missing public writer"
  let some oldType := m.types[helper]? | throw "missing writer type"
  let next := m.funcs.length
  let callee := writer helper count digit
  let ty : FuncType := { params := callee.params, results := callee.results }
  let caller := renderer kind entry helper count 0
  let funcs := (m.funcs.set helper callee).set entry caller
  let types := m.types.set helper ty ++ [oldType]
  return { m with
    funcs := funcs ++ [{ old with typeIdx := some next }]
    types
    gcTypes := types.map fun t => { comp := .func t }
    exports := m.exports.filter (fun e => e.name != name) ++ [{name, funcIdx := next}] }

end Verified.Memory.LineCode
