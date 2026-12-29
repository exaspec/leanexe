module

public import Lean

public section

namespace ArtifactAudit

/-! Compare the file audits with the source theorems.  Look for the module
argument in each conclusion independently of the generator's namespace
filters and argument positions.  During replay, compare the byte literal with
the file and each theorem with the corresponding statement in its imports. -/

open Lean

private def specs : Array Name := #[
  `LeanExe.Pipeline.ImplementsA, `LeanExe.Pipeline.ImplementsPureA, `Verified.ImplementsTables,
  `Verified.ImplementsStatic, `Verified.FunSpec, `Verified.Calls, `Verified.Call, `Verified.CallSpec,
  `Wasm.Runs]

private def transferred (src dst : Name) : Expr → Expr
  | .forallE n t b bi => .forallE n t (transferred src dst b) bi
  | ty => mkAppN ty.getAppFn (ty.getAppArgs.map fun x =>
      if x.isConstOf src then mkConst dst else x)

def localDecl (env : Environment) (mod decl : Name) : IO ConstantInfo := do
  let some idx := env.getModuleIdxFor? decl | throw (IO.userError s!"unknown declaration {decl}")
  unless env.header.moduleNames[idx.toNat]! == mod do
    throw (IO.userError s!"{decl} does not belong to {mod}")
  let some info := env.find? decl | throw (IO.userError s!"missing declaration {decl}")
  return info

def checkProof (env : Environment) (mod decl : Name) (uses : List Name) : IO Expr := do
  let .thmInfo thm ← localDecl env mod decl | throw (IO.userError s!"expected theorem {decl}")
  let used := thm.value.getUsedConstants
  for dep in uses do
    unless used.contains dep do
      throw (IO.userError s!"{decl} does not use {dep}")
  return thm.type

private def checkBytes (env : Environment) (mod ns : Name) (path : String) : IO Unit := do
  let some lit := (← localDecl env mod (ns ++ `bytes)).value?
    | throw (IO.userError s!"expected a definition of {ns}.bytes")
  let some (_, values) := (lit.app1? ``ByteArray.mk).bind Expr.arrayLit?
    | throw (IO.userError "expected a byte array literal")
  let bytes ← IO.FS.readBinFile path
  unless values.length == bytes.size do throw (IO.userError s!"{path}: byte count differs")
  for e in values, b in bytes.data, i in [:bytes.size] do
    unless e == toExpr b do throw (IO.userError s!"{path}: proof differs at byte {i}")

def checkInstance (env : Environment) (mod decl lemma : Name) (args : Array Expr)
    (uses : List Name) : IO Unit := do
  let actual ← checkProof env mod decl (lemma :: uses)
  let some info := env.find? lemma | throw (IO.userError s!"unknown theorem {lemma}")
  let mut ty := info.type
  for arg in args do
    let .forallE _ _ body _ := ty | throw (IO.userError s!"unexpected type of {lemma}")
    ty := body.instantiate1 arg
  unless ty == actual do throw (IO.userError s!"{decl} changed the specification of {lemma}")

def checkFile (env : Environment) (mod ns src fmt : Name) (path : String)
    (uses : List Name) : IO Unit := do
  checkBytes env mod ns path
  let file ← checkProof env mod (ns ++ `file) uses
  let artifact := mkApp4 (mkConst `Verified.Memory.Artifact) (mkConst src)
    (mkConst (ns ++ `module)) (mkConst (ns ++ `bytes)) (mkConst fmt)
  unless file == artifact do throw (IO.userError s!"{ns}: unexpected file theorem")
  let args := artifact.getAppArgs.push (mkConst (ns ++ `file))
  for label in [`equivalent, `implements] do
    checkInstance env mod (ns ++ label) (`Verified.Memory.Artifact ++ label) args [ns ++ `file]

def checkRecipe (env : Environment) (mod ns src recipe fmt : Name) (path : String) :
    IO Unit := do
  let target := mkApp2 (mkConst `LeanExe.Optimization.Recipe.output)
    (mkConst (`LeanExe.Optimization.Recipe ++ recipe)) (mkConst src)
  let dst ← localDecl env mod (ns ++ `module)
  unless dst.value? == some target do throw (IO.userError s!"{ns}: wrong recipe or source")
  checkFile env mod ns src fmt path [`Verified.Memory.certifyWith, ns ++ `encoded]

def entries (env : Environment) (src ns : Name) (replay : Option Name) : IO (Array String) := do
  let some idx := env.getModuleIdxFor? src | throw <| IO.userError s!"unknown source {src}"
  let mut expected := (#[] : Array String)
  for decl in env.header.moduleData[idx.toNat]!.constNames do
    let some info := env.find? decl | continue
    unless info.isTheorem && info.levelParams.isEmpty do continue
    let conclusion := info.type.getForallBody
    let some spec := conclusion.getAppFn.constName? | continue
    unless specs.contains spec && conclusion.getAppArgs.any (·.isConstOf src) do continue
    let base := decl.getPrefix
    let label := if base.getPrefix == src.getPrefix then
        s!"{base.getString!}.{decl.getString!}" else decl.getString!
    if let some mod := replay then
      let dst := ns ++ label.toName
      let ty ← checkProof env mod dst [decl, ns ++ `equivalent]
      unless ty == transferred src (ns ++ `module) info.type do
        throw (IO.userError s!"{dst} changed the specification of {decl}")
    expected := expected.push label
  return expected

end ArtifactAudit
