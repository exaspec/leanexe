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

def commandModule (imports : List ImportDecl) (body : Program) (path : List UInt8 := []) : Module :=
  let f : Wasm.Function := { typeIdx := some imports.length, body }
  let types := imports.map (fun im => FuncType.mk im.params im.results) ++ [Encoding.Spec.signature f]
  { imports, funcs := [f], types, gcTypes := types.map fun t => { comp := .func t }
    exports := [⟨"_start",imports.length⟩], memory := some { pagesMin := 1, pagesMax := some 1, data :=
      [{offset := some 0, bytes := path}] } }

/-- Report a Preview 1 errno via proc_exit. This exercises error paths
which are unreachable from the checked Lean examples. -/
def probe (name : String) (ps : List ValueType) (body : Program) (path : List UInt8 := []) : Module :=
  commandModule [⟨"wasi_snapshot_preview1", name, ps, [.i32]⟩,
     ⟨"wasi_snapshot_preview1", "proc_exit", [.i32], []⟩]
    (body ++ [.call 0, .call 1, .unreachable]) path

/-- Return the entire record, even on error, to detect partial writes. -/
def statProbe : Module :=
  commandModule [⟨"wasi_snapshot_preview1", "fd_filestat_get", [.i32,.i32], [.i32]⟩,
    ⟨"wasi_snapshot_preview1", "fd_write", [.i32,.i32,.i32,.i32], [.i32]⟩,
    ⟨"wasi_snapshot_preview1", "proc_exit", [.i32], []⟩]
    [.const 3,.const 65472,.call 0,
     .const 0,.const 65472,.store32 0,.const 4,.const 64,.store32 0,
     .const 1,.const 0,.const 1,.const 8,.call 1,.drop,.call 2,.unreachable]

def pathProbe (path : List UInt8) (oflags fdflags : UInt32 := 0) : Module :=
  probe "path_open" [.i32,.i32,.i32,.i32,.i32,.i64,.i64,.i32,.i32]
    [.const 3,.const 0,.const 0,.const path.length.toUInt32,.const oflags,
     .constI64 2,.constI64 0,.const fdflags,.const 8] path

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  emit root "fault" (probe "random_get" [.i32,.i32] [.const 65535,.const 2])
  emit root "signature" (probe "random_get" [.i64] [.constI64 0])
  emit root "stat" statProbe
  emit root "close" (probe "fd_close" [.i32] [.const 3])
  emit root "twice" (probe "fd_close" [.i32]
    [.const 3, .call 0, .iff 0 0 [.unreachable] [] [] [], .const 3])
  emit root "escape" (pathProbe "../f".toUTF8.data.toList)
  emit root "invalid" (pathProbe [0xed,0xa0,0x80])
  emit root "utf8" (pathProbe "αβ𐐀".toUTF8.data.toList)
  emit root "sync" (pathProbe [102] 0 2)
  emit root "badflags" (pathProbe [102] 6)
  emit root "readall" WasiReadAll.command.module
  emit root "clockrandom" WasiClockRandom.command.module
  emit root "files" WasiFiles.command.module
  emit root "prestat" WasiPrestat.command.module
  emit root "args" WasiSys.command.module
  emit root "environ" WasiSysEnviron.command.module
