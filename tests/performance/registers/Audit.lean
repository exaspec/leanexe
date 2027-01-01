import LeanExe.FileNat
import TestSupport.ArtifactAudit

open Lean ArtifactAudit

def byteLiteral (path : String) : IO Expr := do
  let bytes ← IO.FS.readBinFile path
  return mkApp (mkConst ``ByteArray.mk) (toExpr bytes.data)

def checkRaw (env : Environment) (mod decl : Name) (path : String) : IO Unit := do
  unless (← localDecl env mod decl).value? == some (← byteLiteral path) do
    throw (IO.userError s!"{decl} differs from {path}")

def checkObject (env : Environment) (mod ns : Name) : IO Unit := do
  let ty ← checkProof env mod (ns ++ `exact_object) [ns ++ `baseline_file_decode, ns ++ `kept]
  let some (_, left, right) := ty.eq?
    | throw (IO.userError "expected an equation for the compiled object")
  let bytes ← byteLiteral "build/registers/compiled.wasm"
  let contents := mkApp (mkConst `LeanExe.X86.Link.Disk.contents) (mkConst (ns ++ `obj))
  unless left == mkApp (mkConst `LeanExe.X86.Native.Object.compileObject) bytes &&
      right.isAppOfArity ``Except.ok 3 && right.appArg! == contents do
    throw (IO.userError "unexpected Wasm file or object in the compilation theorem")

def checkDisk (env : Environment) (mod decl : Name) (path : String) : IO Unit := do
  let some lit := (← localDecl env mod decl).value?
    | throw (IO.userError s!"missing file literal {decl}")
  let bytes ← IO.FS.readBinFile path
  let n := LeanExe.FileNat.natOfBytesPaired bytes.toList
  unless lit == mkApp2 (mkConst `LeanExe.Elf64.Disk.mk) (mkNatLit n) (mkNatLit bytes.size) do
    throw (IO.userError s!"{decl} differs from {path}")

def checkMapping (env : Environment) (mod ns decl : Name) (machine : Nat) (symbol : String)
    (addr pos : Name) (len : Nat) (raw : Name) : IO Unit := do
  let ty ← checkProof env mod (ns ++ decl) [`LeanExe.Elf64.functionAt]
  let expected := mkAppN (mkConst `LeanExe.Elf64.FunctionAt) #[mkConst (ns ++ `exe), mkNatLit machine,
    toExpr symbol, mkConst (ns ++ addr), mkConst (ns ++ pos), mkNatLit len, mkConst (ns ++ raw)]
  unless ty == expected do throw (IO.userError s!"unexpected statement for {symbol}")

def executes (ns bytes statement pos : Name) (len : Nat) : Expr :=
  let range := mkApp3 (mkConst bytes) (mkConst (ns ++ `exe)) (mkConst (ns ++ pos)) (mkNatLit len)
  mkApp (mkConst statement) (mkApp (mkConst `List.toByteArray) range)

def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "expected a register loop file module")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  let (ns, expected, uses) ← match name with
    | "TestSupport.RegisterLoop.ArmFile" => do
      let ns := `RegisterLoop
      checkMapping env mod ns `registerAt 183 "register_loop" `address `position 20 `raw
      checkRaw env mod (ns ++ `ordinary) "build/registers/compiled.bin"
      checkMapping env mod ns `compiledAt 183 "compiled_text" `textAddress `textPosition 260 `ordinary
      let arm := executes ns `LeanExe.Elf64.Disk.bytes
      pure (ns, mkApp2 (mkConst `And) (arm `RegisterLoop.Arm.Executes `position 20)
        (arm `RegisterLoop.ArmCompiled.Executes `textPosition 260), [`baseline, `compiledAt])
    | "DirectX86.RegisterLoopFile" => do
      let ns := `LeanExe.X86.RegisterBaseline
      checkMapping env mod ns `registerAt 62 "register_loop" `address `position 22 `raw
      checkDisk env mod (ns ++ `obj) "build/registers/compiled.o"
      checkObject env mod ns
      let _ ← checkProof env mod (ns ++ `execution) [ns ++ `exact_object, ns ++ `kept, ns ++ `computes]
      pure (ns, executes ns `LeanExe.X86.Link.Disk.bytes `RegisterLoop.Amd64.Executes `position 22, [])
    | _ => throw (IO.userError s!"unexpected module {name}")
  checkRaw env mod (ns ++ `raw) "build/registers/register.bin"
  checkDisk env mod (ns ++ `exe) "build/registers/run"
  let linked ← checkProof env mod (ns ++ `linked)
    (`LeanExe.Elf64.FunctionAt.transfer :: (`register :: `registerAt :: uses).map (ns ++ ·))
  unless linked == expected do throw (IO.userError "unexpected linked execution statement")
  IO.println s!"Checked {ns} input and ELF bytes, function mappings, and linked execution"
