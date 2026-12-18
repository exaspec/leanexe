module

public import DirectX86.Decision
public import DirectX86.Simulation
public import LeanExe.ProofKit.Sequencing

@[expose] public section

open Wasm

namespace LeanExe.X86.Decision

variable {n : Nat} {α : Type} (args : Fin n → UInt64) (m : Module) (st : Store α) (env : HostEnv α)

def state (args : Fin n → UInt64) (ls vs : List Value) : Locals := ⟨params args, ls, vs⟩

theorem test_exec (fuel : Nat) (ls : List Value) (i j : Fin n) :
    exec (fuel+1) m st (state args ls [])
        [.localGet i, .localGet j, .ltUI64, .extendUI32, .eqzI64] env =
      .Fallthrough st (state args ls [.i32 (if args i < args j then 0 else 1)]) := by
  by_cases h : args i < args j <;>
    simp [exec, execOne.eq_def, state, Locals.get, params, h]

/-- The chosen arm writes one scratch local. The following read obtains
that same word and leaves the parameters and store intact. -/
theorem join_exec {fuel k : Nat} {ls next : List Value} {v : UInt64} {c : UInt32}
    {left right : Program} (room : k < next.length)
    (h : exec (fuel+1) m st (state args ls []) (if c ≠ 0 then left else right) env =
      .Fallthrough st (state args next [.i64 v])) :
    exec (fuel+1+1) m st (state args ls [.i32 c])
      [.iff 0 0 (left ++ [.localSet (n+k)]) (right ++ [.localSet (n+k)]) [] [],
        .localGet (n+k)] env =
      .Fallthrough st (state args (next.set k (.i64 v)) [.i64 v]) := by
  have selected : (if c ≠ 0 then left ++ [.localSet (n+k)] else right ++ [.localSet (n+k)]) =
      (if c ≠ 0 then left else right) ++ [.localSet (n+k)] := by split <;> rfl
  unfold state at *
  simp only [exec, execOne.eq_def, selected, exec_append_match, h]
  simp [Locals.set?, Locals.get, params, room]

theorem code_exec (t : Decision n) (fuel k : Nat) (ls : List Value)
    (space : k + t.depth ≤ ls.length) (enough : t.depth ≤ fuel) :
    ∃ next, next.length = ls.length ∧ exec (fuel+1) m st (state args ls []) (t.code (n+k)) env =
      .Fallthrough st (state args next [.i64 (t.eval args)]) := by
  induction t generalizing fuel k ls with
  | arg i =>
    refine ⟨ls, rfl, ?_⟩
    simp [code, eval, state, exec, execOne.eq_def, Locals.get, params]
  | lt i j yes no iy ino =>
    simp only [depth] at space enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have pre := test_exec args m st env (fuel+1) ls i j
      rw [code]
      generalize hyes : yes.code (n+k+1) = right
      generalize hno : no.code (n+k+1) = left
      have arm :
          ∃ next, next.length = ls.length ∧
            exec (fuel+1) m st (state args ls [])
              (if (if args i < args j then (0 : UInt32) else 1) ≠ 0 then left else right) env =
            .Fallthrough st (state args next [.i64 ((lt i j yes no).eval args)]) := by
        subst left right
        by_cases h : args i < args j
        · simpa [eval, h, Nat.add_assoc] using iy fuel (k+1) ls (by omega) (by omega)
        · simpa [eval, h, Nat.add_assoc] using ino fuel (k+1) ls (by omega) (by omega)
      obtain ⟨next, len, h⟩ := arm
      refine ⟨next.set k (.i64 ((lt i j yes no).eval args)), by simpa using len, ?_⟩
      have branch := join_exec args m st env (k := k) (by omega) h
      refine (exec_append_match (fuel+1+1) m env st (state args ls [])
        [.localGet i, .localGet j, .ltUI64, .extendUI32, .eqzI64]
        [.iff 0 0 (left ++ [.localSet (n+k)]) (right ++ [.localSet (n+k)]) [] [],
          .localGet (n+k)]).trans ?_
      rw [pre]
      exact branch

#print axioms code_exec

end LeanExe.X86.Decision
