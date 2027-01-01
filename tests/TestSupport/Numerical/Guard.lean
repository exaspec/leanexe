module

public import LeanExe.ProofKit.Sequencing

@[expose] public section

open Wasm

namespace Performance.Numerical

def Oversize (m : Module) : Prop :=
  ∀ (env : HostEnv Unit) (s : Store Unit) (x y b k n : UInt64) (f : UInt32)
    (fuel : Nat), 2 ≤ fuel → 536870912 ≤ n →
      run fuel m 4 s [.f32 f, .i64 n, .i64 b, .i64 y, .i64 x] env = .Trap s "unreachable" ∧
      run fuel m 5 s [.i64 n, .i64 k, .i64 b, .i64 y, .i64 x] env = .Trap s "unreachable"

theorem prefixTrap {m : Module} {idx : Nat} {s : Store Unit} {args : List Value}
    {env : HostEnv Unit} {fuel n : Nat} (enough : 2 ≤ fuel)
    (size : UInt64) (large : 536870912 ≤ size)
    (f : Wasm.Function) (imports : m.imports = []) (found : m.funcs[idx]? = some f)
    (guard : f.body.drop n = .iff 0 0 [.unreachable] [] :: f.body.drop (n + 1))
    (test : match exec 2 m s (f.toLocals (args.take f.numParams).reverse) (f.body.take n) env with
      | .Fallthrough st l => st = s ∧ l.values = [.i32 (if size ≥ 536870912 then 1 else 0)]
      | _ => False) :
    run fuel m idx s args env = .Trap s "unreachable" := by
  have two : run 2 m idx s args env = .Trap s "unreachable" := by
    rw [run, imports]
    simp only [List.length_nil, List.getElem?_nil, Nat.sub_zero, found]
    rw [← List.take_append_drop n f.body, exec_append_match]
    cases h : exec 2 m s (f.toLocals (args.take f.numParams).reverse) (f.body.take n) env <;>
      rw [h] at test <;> try contradiction
    obtain ⟨rfl, hs⟩ := test
    rw [guard]
    simp only [ge_iff_le, ite_eq_left large] at hs
    simp [exec_iff_cons hs, exec, execOne.eq_def]
  rw [run_fuel_mono enough (by rw [two]; simp), two]

#print axioms prefixTrap

end Performance.Numerical
