module

public import DirectX86.Structured
public import Interpreter.Wasm.Semantics

/-! Interpret a symbolic frame at any argument vector. -/

@[expose] public section

open Wasm X86.Demo
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat} {α : Type} (a : Fin n → UInt64)

def value (t : Tree n) := (t.close a).eval.toUInt64

def test (t : Tree n) := (t.close a).eval.toBitVec.msb

def Sym.eval : Sym n → Value
  | .word t => .i64 (value a t)
  | .bit t => .i32 (if test a t then 1 else 0)

def State.eval (s : State n) : Locals :=
  ⟨s.params.map (Sym.eval a), s.locals.map (Sym.eval a), s.stack.map (Sym.eval a)⟩

def Exit.eval (st : Store α) : Exit n → Continuation α
  | .next s => .Fallthrough st (s.eval a)
  | .branch j s => .Break j st (s.eval a)
  | .done vs => .Return st (vs.map (Sym.eval a))

theorem close_binary (op : BinOp) (x y : Tree n) :
    ((binary op x y).close a).eval = op.eval (x.close a).eval (y.close a).eval := by
  unfold binary
  split <;> rfl

theorem test_less (x y : Tree n) :
    test a (less x y) = true ↔ value a x < value a y := by
  simp only [test, value, less, close_binary]
  have inv (u : Int64) : BinOp.xor.eval u (Tree.close a (.const (-1))).eval = ~~~u := by
    apply Int64.toBitVec_inj.mp
    exact BitVec.xor_allOnes
  rw [inv, inv]
  exact borrow_bit (x.close a).eval.toBitVec (y.close a).eval.toBitVec

theorem test_zero (x : Tree n) : test a (isZero x) = true ↔ value a x = 0 := by
  rw [isZero, test_less]
  change value a x < 1 ↔ _
  exact UInt64.lt_one_iff

theorem test_equal (x y : Tree n) :
    test a (isZero (binary .xor x y)) = true ↔ value a x = value a y := by
  rw [test_zero]
  change value a (binary .xor x y) = 0 ↔ _
  have h : value a (binary .xor x y) = value a x ^^^ value a y := by
    simp only [value, close_binary]
    rfl
  rw [h]
  exact UInt64.xor_eq_zero_iff

theorem test_not (x : Tree n) :
    test a (binary .xor x (.const (-1))) = !test a x := by
  simp only [test, close_binary]
  change ((x.close a).eval.toBitVec ^^^ BitVec.allOnes 64).msb = _
  rw [BitVec.xor_allOnes, BitVec.msb_not]
  simp

theorem get_eval (s : State n) (i : Nat) :
    (s.eval a).get i = (s.get i).map (Sym.eval a) := by
  simp only [State.get, State.eval, Locals.get, List.length_map, List.getElem?_map]
  split
  · rfl
  split
  · rfl
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem put_eval {s u : State n} {i : Nat} {v : Sym n} (h : s.put i v = some u) :
    (s.eval a).set? i (v.eval a) = some (u.eval a) := by
  unfold State.put at h
  split at h
  · rename_i lt
    cases h
    simp [State.eval, Locals.set?, lt, List.map_set]
  · rename_i ge
    split at h <;> try contradiction
    rename_i lt
    cases h
    simp [State.eval, Locals.set?, ge, lt, List.map_set]

theorem zeros_eval {ts : List ValueType} {vs : List (Sym n)}
    (h : ts.mapM zero = some vs) :
    vs.map (Sym.eval a) = ts.map ValueType.zero := by
  induction ts generalizing vs with
  | nil => cases h; rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, found, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, ok, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.map_cons, ih ok, List.map_cons]
    cases t <;> cases found <;> try rfl
    have z : test a (.const 0) = false := by
      change (0 : BitVec 64).msb = false
      decide +kernel
    simp [Sym.eval, z, ValueType.zero]

#print axioms test_less
#print axioms test_equal
#print axioms put_eval
#print axioms zeros_eval

end LeanExe.X86.Runtime.Structured
