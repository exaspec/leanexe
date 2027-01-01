module

public import TestSupport.Numerical.Allocator

@[expose] public section

open Wasm LeanExe.Pipeline LeanExe.ProofKit LeanExe.Optimization

namespace Performance.Depth

variable {m : Module} {env : HostEnv Unit} {s : Store Unit} {l : Locals}
  {p : Program} {h : Heap} {a b : Facts} {n : Nat}

def Argument (s : Store Unit) (a : Facts) : Continuation Unit → Prop
  | .Fallthrough st t => st = s ∧ Holds a t ∧ ∃ bytes, t.values = [.i64 bytes]
  | .Trap .. | .Invalid .. => True
  | _ => False

def request (src dst : Nat) : Program :=
  [.iff 0 0 [.unreachable] [], .localGet src, .localTee dst, .constI64 1, .addI64,
   .constI64 3, .shlI64]

theorem argument (len src dst : Nat) (size : UInt64) (known : (src,size) ∈ a)
    (free : writable a dst = true) (shape : p = p.take len ++ request src dst)
    (test : match exec 2 m s l (p.take len) env with
      | .Fallthrough st t => st = s ∧ t.values = [.i32 (if size ≥ 536870912 then 1 else 0)] ∧ Holds a t
      | _ => False) :
    Argument s a (exec 2 m s l p env) := by
  rw [shape, exec_append_match]
  cases e : exec 2 m s l (p.take len) env <;> rw [e] at test <;> try contradiction
  case Fallthrough st t =>
    obtain ⟨rfl, values, saved⟩ := test
    have read : t.get src = some (.i64 size) := saved _ known
    by_cases large : size ≥ 536870912
    · rw [ite_eq_left large] at values
      simp [request, exec_iff_cons values, exec, execOne.eq_def, Argument]
    rw [ite_eq_right large] at values
    simp only [request, exec_iff_cons values, ne_eq, not_true_eq_false, ite_false,
      exec, execOne.eq_def, List.take_zero, List.drop_zero, List.nil_append]
    have rd : ({t with values := []} : Locals).get src = some (.i64 size) := read
    simp only [rd]
    cases set : ({t with values := [.i64 size]} : Locals).set? dst (.i64 size) with
    | none => trivial
    | some u =>
      have stack := Stable.stack_set set
      simp only [stack]
      exact ⟨rfl, ((saved.push [.i64 size]).write free set).push _, _, rfl⟩

theorem afterAlloc (len : Nat) (limit : Alloc.Limit m) (valid : h.At s)
    (fuel : h.free.length + 6 ≤ n)
    (shape : p.drop len = .call 0 :: p.drop (len+1))
    (arg : Argument s a (exec 2 m s l (p.take len) env))
    (tail : Covers n a b (p.drop (len+1))) : Done b (exec n m s l p env) := by
  have ready : exec 2 m s l (p.take len) env ≠ .OutOfFuel := by
    intro eq
    rw [eq] at arg
    exact arg
  obtain ⟨f,rfl⟩ : ∃ f, n = f + 1 := ⟨n-1, by omega⟩
  rw [← List.take_append_drop len p, exec_append_match,
    exec_fuel_mono (show 2 ≤ f+1 by omega) ready, shape]
  cases e : exec 2 m s l (p.take len) env <;> rw [e] at arg <;> try exact arg
  case Fallthrough st t =>
    obtain ⟨rfl, saved, bytes, values⟩ := arg
    have done := limit env st h bytes f valid (by omega)
    simp only [exec_cons, execOne.eq_def (inst := .call 0), values]
    cases r : run f m 0 st [.i64 bytes] env <;> rw [r] at done <;>
      first | exact False.elim done | trivial | exact tail (f+1) le_rfl _ _ _ _ (saved.push _)

#print axioms argument
#print axioms afterAlloc

end Performance.Depth
