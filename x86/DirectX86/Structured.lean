module

public import DirectX86.Symbolic

/-! Control-directed lowering. Every path must produce a result. Split the
work allowance between symbolic arms, including the rest of the caller.
A failed path discards the entire proposal. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Runtime.Structured

abbrev Resume (n : Nat) := Exit n → Nat → Option (Tree n)
abbrev Plan (n : Nat) := Resume n → Nat → Option (Tree n)
abbrev Step (n : Nat) := State n → Instruction → Plan n

variable {n : Nat}

def send (e : Exit n) : Plan n := fun k => k e

def fork (x : Tree n) (yes no : Plan n) : Plan n := fun k gas =>
  match x with
  | .const c => if c.toBitVec.msb then yes k gas else no k gas
  | _ => do
    let a ← yes k (gas / 2)
    let b ← no k (gas / 2)
    return .selectNegative x a b

def seq (step : Step n) : Program → State n → Plan n
  | [], s => send (.next s)
  | i :: p, s => fun k => step s i fun e =>
    match e with
    | .next u => seq step p u k
    | other => k other

def scope (step : Step n) (s : State n) (pa ra : Nat) (p : Program) : Plan n :=
  fun k => seq step p s fun e => k (e.leave ra (s.stack.drop pa))

def repeatBody (step : Step n) (s : State n) (pa ra : Nat) (p : Program)
    (ps rs : List ValueType) : Plan n :=
  fun k => seq step p s fun e =>
    let below := s.stack.drop pa
    match e with
    | .branch 0 u => step (u.join pa below) (.loop pa ra p ps rs) k
    | other => k (other.leave ra below)

def invoke (step : Step n) (f : Function) (s : State n) : Plan n := fun k gas => do
  let ls ← f.locals.mapM zero
  let entry := State.mk (s.stack.take f.numParams).reverse ls []
  seq step f.body entry (fun e left => do
    let vs ← e.result
    k (.next {s with stack := vs.take f.results.length ++ s.stack.drop f.numParams}) left) gas

def dispatch (m : Module) (step : Step n) (s : State n) : Instruction → Plan n
  | .block pa ra p _ _ => scope step s pa ra p
  | .loop pa ra p ps rs => repeatBody step s pa ra p ps rs
  | .iff pa ra yes no _ _ => match s.stack with
    | .bit c :: vs => fork c (scope step {s with stack := vs} pa ra yes)
        (scope step {s with stack := vs} pa ra no)
    | _ => fun _ _ => none
  | .br i => send (.branch i s)
  | .br_if i => match s.stack with
    | .bit c :: vs => fork c (send (.branch i {s with stack := vs})) (send (.next {s with stack := vs}))
    | _ => fun _ _ => none
  | .ret => send (.done s.stack)
  | .call i => match m.funcs[i]? with
    | some f => invoke step f s
    | none => fun _ _ => none
  | .select => match s.stack with
    | .bit c :: b :: a :: vs => fork c (send (.next {s with stack := a :: vs}))
        (send (.next {s with stack := b :: vs}))
    | _ => fun _ _ => none
  | i => fun k gas => do k (.next (← basic s i)) gas

def translate (m : Module) : Nat → Step n
  | 0 => fun _ _ _ _ => none
  | d+1 => fun s i k gas =>
    match gas with
    | 0 => none
    | left+1 => dispatch m (translate m d) s i k left

/-- Check expansion before assembling a tree with shared subexpressions. -/
def remaining : Tree n → Nat → Option Nat
  | _, 0 => none
  | .arg _, k+1 | .const _, k+1 => some k
  | .un _ a, k+1 => remaining a k
  | .bin _ a b, k+1 => do remaining b (← remaining a k)
  | .selectNegative c a b, k+1 => do remaining b (← remaining a (← remaining c k))

def finish : Resume n := fun e _ => do
  let [.word t] ← e.result | none
  return t

def entry (n : Nat) : State n :=
  ⟨[], [], (List.ofFn fun i : Fin n => Sym.word (.arg i)).reverse⟩

def control : Instruction → Bool
  | .iff .. | .block .. | .loop .. | .br_if .. | .br .. | .ret | .select | .call .. => true
  | _ => false

def lower (m : Module) (idx n : Nat) : Option (Tree n) := do
  let f ← m.funcs[idx]?
  if m.imports = [] ∧ f.params = List.replicate n .i64 ∧ f.results = [.i64] then
    guard (f.body.any control)
    let t ← invoke (translate m 64) f (entry n) finish 4096
    guard ((remaining t 4096).isSome)
    return t
  else none

end LeanExe.X86.Runtime.Structured
