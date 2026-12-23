module

public import DirectX86.RuntimeTree

/-! Word expressions and symbolic Wasm frames. A predicate denotes the
high bit of its expression. Constant folding lets a loop with a known
induction variable reach its exit during translation. -/

@[expose] public section

open Wasm X86.Demo
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat}

def binary (op : BinOp) (a b : Tree n) : Tree n :=
  match a, b with
  | .const x, .const y => .const (op.eval x y)
  | _, _ => .bin op a b

def less (x y : Tree n) : Tree n :=
  let inv := fun t => binary .xor t (.const (-1))
  binary .or (binary .and (inv x) y)
    (binary .and (inv (binary .xor x y)) (binary .sub x y))

def isZero (x : Tree n) := less x (.const 1)

inductive Sym (n : Nat) where
  | word (t : Tree n)
  | bit (t : Tree n)

def zero : ValueType → Option (Sym n)
  | .i64 => some (.word (.const 0))
  | .i32 => some (.bit (.const 0))
  | _ => none

structure State (n : Nat) where
  params : List (Sym n)
  locals : List (Sym n)
  stack : List (Sym n)

def State.get (s : State n) (i : Nat) : Option (Sym n) :=
  if i < s.params.length then s.params[i]?
  else s.locals[i-s.params.length]?

def State.put (s : State n) (i : Nat) (v : Sym n) : Option (State n) :=
  if i < s.params.length then some {s with params := s.params.set i v}
  else if i < s.params.length + s.locals.length then
    some {s with locals := s.locals.set (i-s.params.length) v}
  else none

def State.push (s : State n) (v : Sym n) := {s with stack := v :: s.stack}

def State.join (s : State n) (arity : Nat) (below : List (Sym n)) :=
  {s with stack := s.stack.take arity ++ below}

inductive Exit (n : Nat) where
  | next (s : State n)
  | branch (k : Nat) (s : State n)
  | done (vs : List (Sym n))

def Exit.leave (arity : Nat) (below : List (Sym n)) : Exit n → Exit n
  | .next s | .branch 0 s => .next (s.join arity below)
  | .branch (k+1) s => .branch k s
  | .done vs => .done vs

def Exit.result : Exit n → Option (List (Sym n))
  | .next s | .branch 0 s => some s.stack
  | .branch (_+1) _ => none
  | .done vs => some vs

def arithmetic (op : BinOp) (s : State n) : Option (State n) :=
  match s.stack with
  | .word y :: .word x :: tail => some {s with stack := .word (binary op x y) :: tail}
  | _ => none

def compare (f : Tree n → Tree n → Tree n) (s : State n) : Option (State n) :=
  match s.stack with
  | .word y :: .word x :: tail => some {s with stack := .bit (f x y) :: tail}
  | _ => none

def basic (s : State n) : Instruction → Option (State n)
  | .nop => some s
  | .drop => match s.stack with
    | _ :: tail => some {s with stack := tail}
    | _ => none
  | .localGet i => (s.get i).map s.push
  | .localSet i => match s.stack with
    | v :: tail => (s.put i v).map fun u => {u with stack := tail}
    | _ => none
  | .localTee i => match s.stack with
    | v :: _ => s.put i v
    | _ => none
  | .constI64 x => some (s.push (.word (.const x.toInt64)))
  | .const x => if x = 0 then some (s.push (.bit (.const 0)))
    else if x = 1 then some (s.push (.bit (.const (-1)))) else none
  | .addI64 => arithmetic .add s
  | .subI64 => arithmetic .sub s
  | .mulI64 => arithmetic .mul s
  | .andI64 => arithmetic .and s
  | .orI64 => arithmetic .or s
  | .xorI64 => arithmetic .xor s
  | .ltUI64 => compare less s
  | .gtUI64 => compare (fun x y => less y x) s
  | .eqI64 => compare (fun x y => isZero (binary .xor x y)) s
  | .eqzI64 => match s.stack with
    | .word x :: tail => some {s with stack := .bit (isZero x) :: tail}
    | _ => none
  | .eqz => match s.stack with
    | .bit x :: tail => some {s with stack := .bit (binary .xor x (.const (-1))) :: tail}
    | _ => none
  | .extendUI32 => match s.stack with
    | .bit x :: tail => some {s with stack := .word (.selectNegative x (.const 1) (.const 0)) :: tail}
    | _ => none
  | _ => none

end LeanExe.X86.Runtime.Structured
