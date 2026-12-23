module

public import DirectX86.LoopPath
public import Interpreter.Wasm.Semantics.Lemmas

/-! Control composition for ordinary machine code. The source fuel only
indexes the derivation. A transfer may fetch any finite number of x86
instructions. Early returns, outer breaks and traps bypass the suffix. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Dispatch

abbrev Assertion := IntRegs → MachineView → Prop
abbrev Post (α : Type) := Continuation α → Assertion

variable {α : Type} {X : Setting} {m : Module} {host : HostEnv α}
  {fuel : Nat} {st : Store α} {s : Locals} {a : IntRegs} {v : MachineView}
  {P Q : Post α} {p q : Program} {i : Instruction}

/-- A terminating derivation must be matched, including a trap or return. -/
def Follows (X : Setting) (out : Continuation α) (Q : Post α) : Assertion :=
  fun a v => out ≠ .OutOfFuel → Path X (Q out) a v

def resume (next : Store α → Locals → Assertion) (Q : Post α) : Post α
  | .Fallthrough t u => next t u
  | other => Q other

theorem Follows.bind {out : Continuation α}
    (h : Follows X out P a v)
    (next : ∀ c b w, P c b w → Path X (Q c) b w) : Follows X out Q a v :=
  fun ends => (h ends).bind (next out)

theorem Follows.single (h : Follows X (execOne fuel m st s i host) Q a v) :
    Follows X (exec fuel m st s [i] host) Q a v := by
  rw [exec]
  cases e : execOne fuel m st s i host <;> rw [e] at h <;> simp only [exec] <;> exact h

theorem exec_append :
    exec fuel m st s (p ++ q) host =
      match exec fuel m st s p host with
      | .Fallthrough t u => exec fuel m t u q host
      | other => other := by
  induction p generalizing st s with
  | nil => simp only [List.nil_append, exec]
  | cons i p ih =>
    rw [List.cons_append, exec, exec]
    cases execOne fuel m st s i host with
    | Fallthrough t u => exact ih
    | _ => rfl

theorem Follows.append {next : Store α → Locals → Assertion}
    (left : Follows X (exec fuel m st s p host) (resume next Q) a v)
    (right : ∀ t u b w, next t u b w → Follows X (exec fuel m t u q host) Q b w) :
    Follows X (exec fuel m st s (p ++ q) host) Q a v := by
  rw [exec_append]
  cases eq : exec fuel m st s p host <;> rw [eq] at left
  case Fallthrough t u =>
    intro done
    exact (left (by intro h; cases h)).bind fun b w ok => right t u b w ok done
  case OutOfFuel => exact fun h => False.elim (h rfl)
  all_goals exact left

def carry (arity : Nat) (below : List Value) (u : Locals) : Locals :=
  {u with values := u.values.take arity ++ below}

def leave (ra : Nat) (below : List Value) : Continuation α → Continuation α
  | .Fallthrough t u | .Break 0 t u => .Fallthrough t (carry ra below u)
  | .Break (k+1) t u => .Break k t u
  | other => other

theorem block {pa ra : Nat} {ps rs : List ValueType}
    (body : Follows X (exec fuel m st s p host) (Q ∘ leave ra (s.values.drop pa)) a v) :
    Follows X (execOne (fuel+1) m st s (.block pa ra p ps rs) host) Q a v := by
  simp only [execOne.eq_def]
  cases eq : exec fuel m st s p host <;> rw [eq] at body
  case Break k t u => cases k <;> exact fun _ => body (by intro h; cases h)
  case OutOfFuel => exact fun h => False.elim (h rfl)
  all_goals exact fun _ => body (by intro h; cases h)

theorem conditional {pa ra : Nat} {ps rs : List ValueType} {x : UInt32} {vs : List Value}
    (top : s.values = .i32 x :: vs)
    (test : Path X (Follows X (execOne (fuel+1) m st {s with values := vs}
      (.block pa ra (if x ≠ 0 then p else q) ps rs) host) Q) a v) :
    Follows X (execOne (fuel+1) m st s (.iff pa ra p q ps rs) host) Q a v := by
  have eq : execOne (fuel+1) m st s (.iff pa ra p q ps rs) host =
      execOne (fuel+1) m st {s with values := vs}
        (.block pa ra (if x ≠ 0 then p else q) ps rs) host := by
    rw [execOne.eq_def, execOne.eq_def, top]
  rw [eq]
  exact fun ends => test.bind fun _ _ run => run ends

abbrev Invariant (α : Type) := Store α → Locals → Assertion

def back (pa ra : Nat) (below : List Value) (I : Invariant α) (Q : Post α) : Post α
  | .Break 0 t u => I t (carry pa below u)
  | other => Q (leave ra below other)

/-- A zero-depth break already executes the native back edge. Restart the
invariant with the source loop arguments, and consume one source depth.
There is no bound in the compiler on the number of trips. -/
theorem loop {pa ra : Nat} {ps rs : List ValueType} {I : Invariant α}
    (init : I st s a v)
    (body : ∀ k, k < fuel → ∀ t u b w, I t u b w →
      Follows X (exec k m t u p host) (back pa ra (u.values.drop pa) I Q) b w) :
    Follows X (execOne fuel m st s (.loop pa ra p ps rs) host) Q a v := by
  induction fuel generalizing st s a v with
  | zero => rw [execOne.eq_def]; exact fun h => False.elim (h rfl)
  | succ f ih =>
    have run := body f (Nat.lt_succ_self f) _ _ _ _ init
    rw [execOne.eq_def]
    simp only []
    cases eq : exec f m st s p host <;> rw [eq] at run
    case Break k t u =>
      cases k with
      | zero =>
        intro ends
        refine (run (by intro h; cases h)).bind ?_
        intro b w next
        exact ih (st := t) (s := carry pa (s.values.drop pa) u) next
          (fun k hk => body k (by omega)) ends
      | succ => exact fun _ => run (by intro h; cases h)
    case OutOfFuel => exact fun h => False.elim (h rfl)
    all_goals exact fun _ => run (by intro h; cases h)

#print axioms Follows.append
#print axioms block
#print axioms conditional
#print axioms loop

end LeanExe.X86.Native.Control
