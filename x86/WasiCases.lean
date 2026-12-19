import DirectX86.Object
import LeanExe.Encoding
import Verified.Examples.WasiClockRandom
import Verified.Examples.WasiReadAll
import Verified.Examples.WasiFiles
import Verified.Examples.WasiPrestat
import Verified.Examples.WasiSys
import Verified.Examples.WasiSysEnviron

open Verified.Examples Wasm

def emit (root : System.FilePath) (name : String) (m : Module) : IO Unit := do
  let wasm ← IO.ofExcept (Encoding.encode m)
  IO.FS.writeBinFile (root / s!"{name}.wasm") wasm
  let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compileObject wasm)
  IO.FS.writeBinFile (root / s!"{name}.o") obj
  IO.println s!"{name}: {m.imports.length} imports, {m.funcs.length} functions, {obj.size} bytes"

/-- Report a Preview 1 errno via proc_exit. This exercises error paths
which are unreachable from the checked Lean examples. -/
def probe (name : String) (ps : List ValueType) (body : Program) (path := "") : Module :=
  let imports : List ImportDecl :=
    [⟨"wasi_snapshot_preview1", name, ps, [.i32]⟩,
     ⟨"wasi_snapshot_preview1", "proc_exit", [.i32], []⟩]
  let f : Wasm.Function := { typeIdx := some 2, body := body ++ [.call 0, .call 1, .unreachable] }
  let types := imports.map (fun im => FuncType.mk im.params im.results) ++ [Encoding.Spec.signature f]
  { imports, funcs := [f], types, gcTypes := types.map fun t => { comp := .func t }
    exports := [⟨"_start",2⟩], memory := some { pagesMin := 1, pagesMax := some 1, data :=
      [{offset := some 0, bytes := path.toUTF8.data.toList}] } }

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  emit root "fault" (probe "random_get" [.i32,.i32] [.const 65535,.const 2])
  emit root "signature" (probe "random_get" [.i64] [.constI64 0])
  emit root "stat" (probe "fd_filestat_get" [.i32,.i32] [.const 3,.const 65472])
  emit root "escape" (probe "path_open" [.i32,.i32,.i32,.i32,.i32,.i64,.i64,.i32,.i32]
    [.const 3,.const 0,.const 0,.const 4,.const 0,.constI64 2,.constI64 0,.const 0,.const 8] "../f")
  emit root "readall" WasiReadAll.command.module
  emit root "clockrandom" WasiClockRandom.command.module
  emit root "files" WasiFiles.command.module
  emit root "prestat" WasiPrestat.command.module
  emit root "args" WasiSys.command.module
  emit root "environ" WasiSysEnviron.command.module
