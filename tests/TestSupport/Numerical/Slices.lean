module

public import TestSupport.Numerical.Counted
public import TestSupport.Numerical.Fuel

@[expose] public section

open Wasm

namespace Performance.Depth

variable {n : Nat} {a b : Facts} {p : Program}

theorem tailAt (k : Nat) (enough : k ≤ n) (ok : (flat k a p).isSome = true) :
    Covers n a a p :=
  (straight k _ ok).more enough

theorem prefixAt (len k : Nat) (enough : k ≤ n) (ok : (flat k a (p.take len)).isSome = true)
    (rest : Covers n a b (p.drop len)) : Covers n a b p := by
  simpa only [List.take_append_drop] using (tailAt k enough ok).seq rest

theorem copied (src dst : Nat) (x : UInt64) (known : (src,x) ∈ a)
    (free : writable a dst = true) (enough : 1 ≤ n)
    (shape : p = [.localGet src, .localSet dst] ++ p.drop 2)
    (rest : Covers n ((dst,x) :: a) b (p.drop 2)) : Covers n a b p := by
  rw [shape]
  exact ((copy src dst known free).more enough).seq rest

theorem forget {i : Nat} {x : UInt64} (rest : Covers n a b p) :
    Covers n ((i,x) :: a) b p :=
  fun f hf m st l env pre => rest f hf m st l env (Holds.cons.mp pre).2

def inside (p : Program) : Program :=
  match p.drop 2 with
  | .block _ _ [.loop _ _ code _ _] _ _ :: _ => (code.drop 4).take (code.length - 9)
  | _ => []

theorem loopAt (i j : Nat) (y : UInt64) (k : Nat)
    (known : (j,y) ∈ a) (free : writable a i = true)
    (enough : k + y.toNat + 3 ≤ n) (shape : p = counted i j (inside p) ++ p.drop 3)
    (body : ∀ x, Covers k ((i,x)::a) ((i,x)::a) (inside p))
    (rest : Covers n a b (p.drop 3)) : Covers n a b p := by
  rw [shape]
  exact ((loopBound free known body).more enough).seq rest

/-- The bound local is live only from the copy through the end of this loop. -/
theorem copiedLoop (src dst i len : Nat) (y : UInt64)
    (known : (src,y) ∈ a) (free : writable a dst = true)
    (fresh : writable ((dst,y)::a) i = true)
    (enough : y.toNat + 5 ≤ n)
    (save : p = [.localGet src, .localSet dst] ++ p.drop 2)
    (init : (flat 1 ((dst,y)::a) ((p.drop 2).take len)).isSome = true)
    (shape : (p.drop 2).drop len =
      counted i dst (inside ((p.drop 2).drop len)) ++ ((p.drop 2).drop len).drop 3)
    (body : ∀ x, (flat 2 ((i,x)::(dst,y)::a) (inside ((p.drop 2).drop len))).isSome = true)
    (rest : Covers n a b (p.drop (2+len+3))) : Covers n a b p := by
  refine copied src dst y known free (by omega) save ?_
  refine prefixAt len 1 (by omega) init ?_
  refine loopAt i dst y 2 (by simp) fresh (by omega) shape
    (fun x => straight _ _ (body x)) (forget ?_)
  simpa only [List.drop_drop] using rest

variable {m : Module} {idx : Nat} {st : Store Unit} {args : List Value} {env : HostEnv Unit}

theorem startAt {l : Locals} (len : Nat) (enough : 2 ≤ n)
    (init : match exec 2 m st l (p.take len) env with
      | .Fallthrough _ t => Holds a t
      | _ => False)
    (rest : Covers n a b (p.drop len)) : Done b (exec n m st l p env) := by
  have ready : exec 2 m st l (p.take len) env ≠ .OutOfFuel := by
    intro eq
    rw [eq] at init
    exact init
  rw [← List.take_append_drop len p, exec_append_match, exec_fuel_mono enough ready]
  cases eq : exec 2 m st l (p.take len) env <;> rw [eq] at init <;> try contradiction
  exact rest n le_rfl _ _ _ _ init

def half (n : UInt64) := n / 2 + n % 2

theorem half_nat (n : UInt64) : (half n).toNat = (n.toNat+1)/2 := by
  rw [half, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod,
    show (2 : UInt64).toNat = 2 from rfl]
  have := n.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def Complete : Result Unit → Prop
  | .Success .. | .Trap .. | .Invalid .. => True
  | _ => False

theorem completes (f : Wasm.Function) (imports : m.imports = []) (found : m.funcs[idx]? = some f)
    (done : Done a (exec n m st (f.toLocals (args.take f.numParams).reverse) f.body env)) :
    Complete (run n m idx st args env) := by
  rw [run, imports]
  simp only [List.length_nil, List.getElem?_nil, Nat.sub_zero, found]
  cases eq : exec n m st (f.toLocals (args.take f.numParams).reverse) f.body env <;>
    rw [eq] at done <;> first | exact False.elim done | trivial

theorem finished (f : Wasm.Function) (imports : m.imports = []) (found : m.funcs[idx]? = some f)
    (done : Done a (exec n m st (f.toLocals (args.take f.numParams).reverse) f.body env)) :
    run n m idx st args env ≠ .OutOfFuel := by
  have h := completes f imports found done
  intro eq
  rw [eq] at h
  exact h

theorem budget {aborts : Bool} {post : Store Unit → List Value → Prop}
    (h : Runs aborts env m idx st args post)
    (done : run n m idx st args env ≠ .OutOfFuel) {k : Nat} (enough : n ≤ k) :
    Fuel.Allowed aborts post (run k m idx st args env) :=
  Fuel.allowed h (((Fuel.exact_limit h n).mpr done).trans enough)

#print axioms loopAt
#print axioms finished
#print axioms budget

end Performance.Depth
