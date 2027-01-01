module

public import TestSupport.Numerical.Search
public import LeanExe.Pipeline.RuntimeSpec
public import LeanExe.Optimization.Bodies

@[expose] public section

open Wasm LeanExe.Runtime LeanExe.Pipeline LeanExe.ProofKit LeanExe.Optimization

namespace Performance.Depth.Alloc

def Limit (m : Module) : Prop :=
  ∀ (env : HostEnv Unit) (s : Store Unit) (h : Heap) (bytes : UInt64) (f : Nat),
    h.At s → h.free.length + 5 ≤ f → Complete (run f m 0 s [.i64 bytes] env)

variable {m : Module} {t : Nat}

theorem Limit.transfer {m' : Module} (h : Limit m) (eq : Equivalent m m') : Limit m' := by
  intro env s heap bytes f valid fuel
  rcases eq.runs f 0 s [.i64 bytes] env with same | ⟨_,_,_,diff⟩
  · rw [← same]
    exact h env s heap bytes f valid fuel
  · rw [diff]
    trivial

def prep := allocBody.take 18

theorem prepare (m : Module) (env : HostEnv Unit) (s : Store Unit) (t : Nat)
    (bytes : UInt64) {head : UInt64} (hg : s.globals.globals[1]? = some (.i64 head)) :
    exec 2 m s ((allocFunction t).toLocals [.i64 bytes]) prep env =
      .Fallthrough s (slots bytes (allocSize bytes) 0 head 0 0 0) := by
  have shape : prep =
      [.localGet 0, .constI64 7, .addI64, .constI64 8, .divUI64, .constI64 8, .mulI64,
       .localSet 1, .localGet 1, .constI64 8, .ltUI64, .iff 0 0 [.constI64 8, .localSet 1] [],
       .constI64 0, .localSet 6, .constI64 0, .localSet 2, .globalGet 1, .localSet 3] := rfl
  rw [shape]
  by_cases small : (bytes + 7) / 8 * 8 < 8 <;>
    simp [exec, execOne.eq_def, allocFunction, Function.toLocals, allocSize, slots,
      FixedArraySearch.frame, Locals.get, ValueType.zero, small, hg]

set_option maxRecDepth 4096 in
theorem suffix_bound : Covers 5 [] [] (allocBody.drop 19) := straight 5 _ rfl

theorem bound (imports : m.imports = []) (found : m.funcs[0]? = some (allocFunction t)) :
    Limit m := by
  intro env s heap bytes f valid fuel
  have hg : s.globals.globals[1]? = some (.i64 (freeHead heap.free)) := by
    rw [valid.globals]
    rfl
  obtain ⟨f,rfl⟩ : ∃ n, f = n + 1 := ⟨f-1, by omega⟩
  refine completes (a := []) (allocFunction t) imports found ?_
  have start := prepare m env s t bytes hg
  have ok := exec_fuel_mono (show 2 ≤ f+1 by omega) (show
      exec 2 m s ((allocFunction t).toLocals [.i64 bytes]) prep env ≠ .OutOfFuel by
    rw [start]; simp)
  change Done [] (exec (f+1) m s ((allocFunction t).toLocals [.i64 bytes])
    (prep ++ ([.block 0 0 [.loop 0 0 iteration]] ++ allocBody.drop 19)) env)
  rw [exec_append_match, ok, start]
  let l := slots bytes (allocSize bytes) 0 (freeHead heap.free) 0 0 0
  have ends := search m env s hg bytes (allocSize bytes) 0 0 0 valid.freeList
    (fun h => False.elim (h rfl)) (f := f) (by omega)
  have wrap : Done [] (exec (f+1) m s l [.block 0 0 [.loop 0 0 iteration]] env) := by
    simp only [exec_cons, execOne_block]
    change Exit [] (execOne f m s l (.loop 0 0 iteration) env) at ends
    cases e : execOne f m s l (.loop 0 0 iteration) env <;> rw [e] at ends <;>
      try first | exact ends | exact False.elim ends
    case Break idx st' l' =>
      cases idx <;> first | exact False.elim ends | (simp only [blockResult, exec_nil]; exact ends)
  change Done [] (exec (f+1) m s l ([.block 0 0 [.loop 0 0 iteration]] ++ allocBody.drop 19) env)
  rw [exec_append_match]
  cases e : exec (f+1) m s l [.block 0 0 [.loop 0 0 iteration]] env <;> rw [e] at wrap <;>
    first | exact wrap | exact suffix_bound (f+1) (by omega) m _ _ env wrap

#print axioms Limit.transfer
#print axioms bound

end Performance.Depth.Alloc
