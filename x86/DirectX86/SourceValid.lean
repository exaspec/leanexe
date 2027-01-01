module

public import DirectX86.SourceResult
public import DirectX86.SourceScalar
public import DirectX86.SourceLocal
public import DirectX86.SourceGlobal
public import DirectX86.SourceUnary
public import DirectX86.SourceBinary
public import DirectX86.SourceMemory

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

theorem checkStep (ops : ValidOps e n) {f : Frame}
    {ctx : Encoding.Spec.Validity.Context} {op : Wasm.Instruction} {input output : List ValueType}
    (valid : Encoding.Spec.Validity.Instruction ctx op input output) (eq : ctx = f.context e.m)
    (allowed : Native.scalarInstruction op = true) :
    Checks e (n+1) f op input output := by
  induction valid using Encoding.Spec.Validity.Instruction.rec
      (motive_2 := fun _ _ _ _ _ => True) with
  | nop => exact Checks.nop
  | unreachable => exact Checks.unreachable
  | drop => exact Checks.drop
  | unary rule => exact Checks.unary rule
  | binary rule => exact Checks.binary rule allowed
  | const32 x => exact Checks.const x
  | const64 x => exact Checks.constI64 x
  | constF32 x => exact Checks.f32Const x
  | constF64 x => exact Checks.f64Const x
  | localGet _ hit => subst_vars; exact Checks.localGet hit
  | localSet _ hit => subst_vars; exact Checks.localSet hit
  | localTee _ hit => subst_vars; exact Checks.localTee hit
  | globalGet _ hit => subst_vars; exact Checks.globalGet hit
  | globalSet _ hit => subst_vars; exact Checks.globalSet hit
  | call _ _ hit => subst_vars; exact Checks.call ops hit
  | load rule off => exact Checks.load rule off allowed
  | store rule off => exact Checks.store rule off allowed
  | memorySize => exact Checks.memorySize
  | memoryGrow mem => subst_vars; exact Checks.memoryGrow mem
  | block _ body =>
    subst_vars
    simp only [Native.scalarInstruction, Bool.and_eq_true] at allowed
    exact Checks.block fun p base => ops.code (f := f.enter false _ _ p base) body allowed.2
  | loop form body =>
    subst_vars
    refine Checks.loop ?_ (ops (f := f) (.loop form body) allowed)
    simp only [Native.scalarInstruction, Bool.and_eq_true] at allowed
    exact fun p base => ops.code (f := f.enter true _ _ p base) body allowed.2
  | iff _ yes no =>
    subst_vars
    simp only [Native.scalarInstruction, Bool.and_eq_true] at allowed
    exact Checks.iff (fun p base => ops.code (f := f.enter false _ _ p base) yes allowed.1.2)
      (fun p base => ops.code (f := f.enter false _ _ p base) no allowed.2)
  | br _ hit => subst_vars; exact Checks.br hit
  | brIf _ hit => subst_vars; exact Checks.brIf hit
  | ret => subst_vars; exact Checks.ret
  | frame _ _ ih => exact Checks.frame (ih eq allowed)
  | nil => trivial
  | cons => trivial

theorem validOps (e : Env α) (n : Nat) : ValidOps e n := by
  induction n with
  | zero => exact fun _ _ => Checks.zero
  | succ _ ops => exact fun valid => checkStep ops valid rfl

variable {m : Module} {h : Host α} {fn : Function} {im : Native.Image}

theorem source (valid : ScalarValid m) (resolved : h.resolved m)
    (hit : m.funcs[i]? = some fn) (shape : Shape m st) (admits : h.admits st.host)
    (args : typed vs fn.params) :
    let j := m.imports.length + i
    let start := definedStart m im h j fn st vs
    start.config.Safe ∧ ∀ fuel, Corresponds m im start (run fuel m j st vs.reverse h.env) := by
  let env : Env α := ⟨m,h,valid,resolved⟩
  have all := fun n => ValidOps.result (validOps env n) (im := im) hit ⟨shape,admits⟩ args
  exact ⟨Settled.safe all,fun n => (all n).corresponds⟩

#print axioms validOps
#print axioms source

end LeanExe.X86.Execution.Fuel
