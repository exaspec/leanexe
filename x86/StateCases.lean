import DirectX86.Object
import LeanExe.Encoding

open Wasm LeanExe.X86.Native

/-- Imports occupy indices 0 through 2, recur is 3 and mixed is 4. -/
def fixtures : List (String × Wasm.Function) :=
  [("recur", { params := [.i64], results := [.i64], body :=
    [.localGet 0, .eqzI64, .iff 0 1 [.constI64 10]
      [.localGet 0, .constI64 1, .subI64, .call 3, .constI64 1, .addI64] [] [.i64]] }),
   -- The taken branch slides three results down by one overlapping slot
   -- across two nested blocks. Fallthrough retains the outer i64 instead.
   ("mixed", { params := [.i32], results := [.i64,.i32,.f64], body :=
    [.constI64 111, .block 0 0 [.block 0 0
      [.constI64 222, .const 333, .f64Const 0x7ff8123456789abc, .localGet 0,
       .br_if 2, .drop, .drop, .drop] [] []] [] [], .const 444, .f64Const 0x8000000000000000] }),
   ("prefix", { params := [.i32], results := [.i64,.i64,.i32,.f64], body :=
    [.constI64 88, .localGet 0, .call 4] }),
   ("touch", { params := [.i64], results := [.i64], body :=
    [.localGet 0, .globalGet 0, .addI64, .localTee 0, .globalSet 0, .localGet 0] }),
   ("read", { params := [.i32], results := [.i64], body := [.localGet 0, .load64 0] }),
   ("write", { params := [.i32,.i64], body := [.localGet 0, .localGet 1, .store64 1] }),
   ("byte", { params := [.i32,.i32], results := [.i32], body :=
    [.localGet 0, .localGet 1, .store8 0, .localGet 0, .load8U 0] }),
   ("word", { params := [.i32,.i32], results := [.i32], body :=
    [.localGet 0, .localGet 1, .store32 0, .localGet 0, .load32 0] }),
   ("overflow", { params := [.i32], results := [.i32], body := [.localGet 0, .load8U 0xffffffff] }),
   ("grow", { params := [.i32], results := [.i32,.i32], body :=
    [.localGet 0, .memoryGrow, .memorySize] }),
   ("choose", { params := [.i64,.i32], results := [.i64], body :=
    [.block 0 1 [.constI64 99,.localGet 0,.localGet 1,.br_if 0,.drop] [] [.i64]] }),
   ("pair", { params := List.replicate 8 .i64, results := [.i64,.i64], body :=
    [.constI64 88, .localGet 7, .localGet 0, .ret, .unreachable] }),
   ("trap", { body := [.nop, .constI64 77, .globalSet 0, .unreachable] }),
   ("host", { params := [.i64], results := [.i64], body :=
    [.constI64 1, .localGet 0, .call 0, .addI64] }),
   ("afterHost", { results := [.i32,.i32], body :=
     [.constI64 0, .call 0, .drop,
      .f32Const 0x3f800000, .f32Const 0x33800000, .f32Add, .i32ReinterpretF32,
      .f32Const 1, .f32Const 1, .f32Add, .i32ReinterpretF32] }),
   ("wrapBits", { params := [.i32], results := [.i64], body :=
     [.localGet 0, .call 2, .drop, .extendUI32] }),
   ("fail", { body := [.call 1, .unreachable] }),
   ("back", { params := [.i32], results := [.i32], body :=
    [.block 0 0 [.loop 0 0 [.localGet 0, .eqz, .br_if 1, .localGet 0,
      .const 0xffffffff, .add, .localSet 0, .br 0] [] []] [] [], .localGet 0] })]

def sample : Module := Id.run do
  let imports : List ImportDecl := [⟨"test","times2",[.i64],[.i64]⟩,⟨"test","fail",[],[]⟩,
    ⟨"test","bits",[.i32],[.i32,.f32]⟩]
  let funcs := fixtures.zipIdx.map fun ((_, f), i) => { f with typeIdx := some (i+imports.length) }
  let types := imports.map (fun im => FuncType.mk im.params im.results) ++
    funcs.map Encoding.Spec.signature
  return { imports, funcs, types, gcTypes := types.map fun t => { comp := .func t }
           globals := [{ init := .i64 9, declaredType := some .i64, sourceInit := some [.constI64 9] },
             { init := .i32 7, isMut := false, declaredType := some .i32, sourceInit := some [.const 7] },
             { init := .i32 0, declaredType := some .i32, sourceInit := some [.const 0] }]
           globalExports := [("counter",0),("limit",1),("narrow",2)]
           memoryExports := [("memory",0)]
           tables := [{ min := 0 }]
           tableExports := [("__indirect_function_table",0)]
           exports := ⟨"bits",2⟩ :: (fixtures.zipIdx.map fun ((name,_), i) => ⟨name,i+imports.length⟩)
           memory := some { pagesMin := 1, pagesMax := some 65536, data :=
             [{ offset := some 3, bytes := [1,2,3] }, { offset := some 4, bytes := [42] }] } }

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  let bytes ← IO.ofExcept (Encoding.encode sample)
  IO.FS.writeBinFile (root / "state.wasm") bytes
  let obj ← IO.ofExcept (Object.compileObject bytes)
  IO.FS.writeBinFile (root / "state.o") obj
  for body in [[Instruction.drop], [.br 1], [.call 30], [.constI64 3, .localSet 1],
      [.constI64 3, .load64 0], [.const 1, .constI64 1, .addI64], [.globalGet 5],
      [.constI64 2, .block 0 0 [.drop] [] []], [.constI64 2, .globalSet 0]] do
    let bad := { sample with funcs := [{ body }], globals := [{init := .i64 0, isMut := false}] }
    if (LeanExe.X86.Native.compile bad).isOk then
      throw <| IO.userError s!"accepted malformed program {repr body}"
  let (_, image) ← IO.ofExcept (LeanExe.X86.Native.fromWasm bytes)
  for bad in [{ sample with globalExports := [("pair", 0)] },
      { sample with memoryExports := [("wrong", 1)] },
      { sample with globalExports := [("wrong", 3)] },
      { sample with tableExports := [("wrong", 1)] }] do
    if (Object.describe bad image).isOk then
      throw <| IO.userError "accepted duplicate or invalid export"
