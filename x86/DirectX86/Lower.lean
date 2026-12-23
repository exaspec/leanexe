module

public import LeanExe.Base
public import Interpreter.Wasm.Syntax

@[expose] public section

/-!
Translate a straight-line Wasm body to an expression in its parameters.
The expression is independent of the argument values. Only the final
translation to Rattle's closed expressions supplies the arguments.
-/

namespace LeanExe.X86

open Wasm

inductive Term (n : Nat) where
  | param (i : Fin n)
  | literal (x : UInt64)
  | add (left right : Term n)
  | sub (left right : Term n)
  | mul (left right : Term n)
  deriving Repr, DecidableEq

variable {n : Nat}

def Term.eval (args : Fin n → UInt64) : Term n → UInt64
  | .param i => args i
  | .literal x => x
  | .add a b => a.eval args + b.eval args
  | .sub a b => a.eval args - b.eval args
  | .mul a b => a.eval args * b.eval args

/-- The head is the top of Talos's operand stack, hence the right operand.
Only parameter reads are supported. The function may declare unused locals. -/
def step (stack : List (Term n)) : Instruction → Option (List (Term n))
  | .localGet i => if h : i < n then some (.param ⟨i, h⟩ :: stack) else none
  | .constI64 x => some (.literal x :: stack)
  | .addI64 => match stack with
    | b :: a :: rest => some (.add a b :: rest)
    | _ => none
  | .subI64 => match stack with
    | b :: a :: rest => some (.sub a b :: rest)
    | _ => none
  | .mulI64 => match stack with
    | b :: a :: rest => some (.mul a b :: rest)
    | _ => none
  | _ => none

def lowerBody (code : Program) (stack : List (Term n)) : Option (Term n) :=
  match code with
  | [] => match stack with
    | [e] => some e
    | _ => none
  | i :: rest => (step stack i).bind (lowerBody rest)

/-- Accept an import-free module at one function index. Runtime functions
elsewhere in the module need no translation because this subset has no calls. -/
def lower (m : Module) (index arity : Nat) : Option (Term arity) :=
  if m.imports.isEmpty then
    match m.funcs[index]? with
    | some f =>
      if f.params = List.replicate arity .i64 ∧ f.results = [.i64] then
        lowerBody f.body []
      else none
    | none => none
  else none

end LeanExe.X86
