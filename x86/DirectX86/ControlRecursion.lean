module

public import DirectX86.ControlCall

/-! Discharge recursive call hypotheses by induction on the depth of a
Wasm derivation. The call specification may depend on the input store,
machine state, resource bound, operand suffix and continuation. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Dispatch

abbrev ResultPost (α : Type) := Result α → Assertion
abbrev Contract (α : Type) :=
  Nat → Nat → Store α → List Value → ResultPost α → Assertion

variable {α : Type} {X : Setting} {m : Module} {host : HostEnv α}
  {st : Store α} {s : Locals} {a : IntRegs} {v : MachineView}
  {idx fuel : Nat} {vs : List Value} {Q : Post α} {R : ResultPost α} {spec : Contract α}

def Invokes (X : Setting) (m : Module) (host : HostEnv α) (spec : Contract α)
    (fuel : Nat) : Prop :=
  ∀ idx st vs R a v, spec fuel idx st vs R a v →
    run fuel m idx st vs host ≠ .OutOfFuel →
    Path X (R (run fuel m idx st vs host)) a v

def resumeCall (s : Locals) : Result α → Continuation α
  | .Success xs t => .Fallthrough t {s with values := xs}
  | .Trap t msg => .Trap t msg
  | .Invalid msg => .Invalid msg
  | .OutOfFuel => .OutOfFuel
  | .Thrown tag xs t => .Throwing tag xs t s

theorem Invokes.call (ih : Invokes X m host spec fuel)
    (ready : Path X (spec fuel idx st s.values R) a v)
    (after : ∀ result b w, R result b w → Path X (Q (resumeCall s result)) b w) :
    Follows X (execOne (fuel+1) m st s (.call idx) host) Q a v := by
  have eq : execOne (fuel+1) m st s (.call idx) host =
      resumeCall s (run fuel m idx st s.values host) := by
    simp only [execOne.eq_def]
    cases run fuel m idx st s.values host <;> rfl
  rw [eq]
  intro ends
  refine ready.bind fun b w pre => (ih _ _ _ _ b w pre ?_).bind (after _)
  intro out
  exact ends (by rw [out]; rfl)

def finish (m : Module) (host : HostEnv α) (fuel : Nat)
    (f : Function) (args : List Value) : Continuation α → Result α
  | .Fallthrough t s | .Break 0 t s =>
    .Success (s.values.take f.results.length ++ args.drop f.numParams) t
  | .Return t xs => .Success (xs.take f.results.length ++ args.drop f.numParams) t
  | .Break (_+1) _ _ => .Invalid "Unexpected break targeting scope out of function"
  | .Trap t msg => .Trap t msg
  | .Invalid msg => .Invalid msg
  | .OutOfFuel => .OutOfFuel
  | .Throwing tag xs t _ => .Thrown tag xs t
  | .ReturnCall j t xs =>
    match runTail fuel m j t xs host with
    | .Success ys u => .Success (ys.take f.results.length ++ args.drop f.numParams) u
    | other => other

def inputs (f : Function) (vs : List Value) := f.toLocals (vs.take f.numParams).reverse

theorem run_def {f : Function} (internal : m.imports[idx]? = none)
    (lookup : m.funcs[idx - m.imports.length]? = some f) :
    run fuel m idx st vs host =
      finish m host fuel f vs (exec fuel m st (inputs f vs) f.body host) := by
  simp only [run, internal, lookup, inputs]
  cases exec fuel m st (f.toLocals (vs.take f.numParams).reverse) f.body host with
  | Break k => cases k <;> rfl
  | _ => rfl

/-- Entry and exit obligations are packaged with the function's body.
Only smaller invocation depths are available during the body proof. -/
def BodyRule (X : Setting) (m : Module) (host : HostEnv α) (spec : Contract α)
    (idx : Nat) (f : Function) : Prop :=
  ∀ fuel, (∀ k, k < fuel → Invokes X m host spec k) →
    ∀ st vs R a v, spec fuel idx st vs R a v →
    Follows X (exec fuel m st (inputs f vs) f.body host) (R ∘ finish m host fuel f vs) a v

def HostRule (X : Setting) (m : Module) (host : HostEnv α) (spec : Contract α) : Prop :=
  ∀ fuel idx, idx < m.imports.length →
    ∀ st vs R a v, spec fuel idx st vs R a v →
    run fuel m idx st vs host ≠ .OutOfFuel →
    Path X (R (run fuel m idx st vs host)) a v

theorem recurse
    (bound : ∀ fuel idx st vs R a v, spec fuel idx st vs R a v →
      idx < m.imports.length + m.funcs.length)
    (imports : HostRule X m host spec)
    (bodies : ∀ i f, m.funcs[i]? = some f → BodyRule X m host spec (m.imports.length+i) f)
    (depth : Nat) : Invokes X m host spec depth := by
  induction depth using Nat.strongRecOn with
  | ind d ih =>
    intro idx st vs R a v pre ends
    by_cases imp : idx < m.imports.length
    · exact imports d idx imp _ _ _ _ _ pre ends
    have size := bound _ _ _ _ _ _ _ pre
    have room : idx - m.imports.length < m.funcs.length := by omega
    have hf := List.getElem?_eq_getElem room
    have rule := bodies _ _ hf
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt imp)] at rule
    rw [run_def (List.getElem?_eq_none (by omega)) hf] at ends ⊢
    apply rule d ih st vs R a v pre
    intro exhausted
    apply ends
    rw [exhausted]
    rfl

#print axioms Invokes.call
#print axioms run_def
#print axioms recurse

end LeanExe.X86.Native.Control
