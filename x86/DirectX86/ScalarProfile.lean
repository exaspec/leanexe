module

public import DirectX86.Memory
public import LeanExe.Encoding.Spec.Types

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

def Typed.scalar : ValueType → Bool
  | .i32 | .i64 | .f32 | .f64 => true
  | _ => false

def NumericTypes (ts : List ValueType) : Prop := ∀ t ∈ ts, Encoding.Numeric t

mutual
  def scalarInstruction : Instruction → Bool
    | .block _ _ body ps rs | .loop _ _ body ps rs | .tryTable _ _ _ body ps rs =>
      ps.all Typed.scalar && rs.all Typed.scalar && scalarProgram body
    | .iff _ _ yes no ps rs =>
      ps.all Typed.scalar && rs.all Typed.scalar && scalarProgram yes && scalarProgram no
    | .vConst .. | .vUnOp .. | .vBinOp .. | .vBitselect | .vTestOp .. | .vShiftOp ..
    | .vSplat .. | .vExtractLane .. | .vReplaceLane .. | .vShuffle .. | .vFma .. | .vDotAdd
    | .v128Load .. | .v128Store .. | .v128LoadExt .. | .v128LoadSplat ..
    | .v128LoadZero .. | .v128LoadLane .. | .v128StoreLane .. => false
    | _ => true

  def scalarProgram : Program → Bool
    | [] => true
    | op :: rest => scalarInstruction op && scalarProgram rest
end

def scalarModule (m : Module) : Bool :=
  m.types.all (fun t => t.params.all Typed.scalar && t.results.all Typed.scalar) &&
  m.imports.all (fun i => i.params.all Typed.scalar && i.results.all Typed.scalar) &&
  m.globals.all (fun g => (globalType g).isOk && scalarProgram (g.sourceInit.getD [])) &&
  m.funcs.all (fun f => f.params.all Typed.scalar && f.results.all Typed.scalar &&
    f.locals.all Typed.scalar && scalarProgram f.body)

theorem scalar_function {m : Module} {f : Function} (h : scalarModule m = true)
    (mem : f ∈ m.funcs) : NumericTypes f.locals ∧ scalarProgram f.body = true := by
  simp only [scalarModule, Bool.and_eq_true] at h
  have fn := List.all_eq_true.mp h.2 f mem
  simp only [Bool.and_eq_true] at fn
  refine ⟨fun t ht => ?_, fn.2⟩
  have ok := List.all_eq_true.mp fn.1.2 t ht
  cases t <;> simp [Typed.scalar, Encoding.Numeric] at ok ⊢

#print axioms scalar_function

end LeanExe.X86.Native
