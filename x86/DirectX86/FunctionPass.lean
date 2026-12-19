module

public import DirectX86.Module

/-! Cut the module generator at any defined function. This accounts
for the stream of indices in the production for loop and for imports
occupying the first indices in the Wasm function space. -/

@[expose] public section

namespace LeanExe.X86.Native

def stubPass (m : Wasm.Module) : Build Unit := do
  for i in [:m.imports.length] do
    mark i
    importStub i

def functions (m : Wasm.Module) (depth : Nat) : Nat → List Wasm.Function → Build Unit
  | _, [] => pure ()
  | i, fn :: tail => do
    compileFunction m (m.imports.length+i) fn depth
    functions m depth (i+1) tail

private def passStep (m : Wasm.Module) (depth : Nat) (fn : Wasm.Function)
    (s : Std.Legacy.Range) : Build (ForInStep Std.Legacy.Range) :=
  match Std.Stream.next? s with
  | none => pure (.done s)
  | some (i, t) => do
    compileFunction m (m.imports.length+i) fn depth
    pure (.yield t)

private theorem pass_eq (m : Wasm.Module) (depth i stop : Nat) (fs : List Wasm.Function)
    (room : i + fs.length ≤ stop) :
    (forIn fs [i:stop] (passStep m depth) >>= fun _ => pure ()) = functions m depth i fs := by
  induction fs generalizing i with
  | nil => simp only [List.forIn_nil, pure_bind, functions]
  | cons fn tail ih =>
    have lt : i < stop := by simp only [List.length_cons] at room; omega
    have step : passStep m depth fn [i:stop] = (do
        compileFunction m (m.imports.length+i) fn depth
        pure (.yield [i+1:stop])) := by
      simp only [passStep, Std.Stream.next?, lt, ↓reduceIte]
    rw [List.forIn_cons, step, functions]
    simp only [bind_assoc, pure_bind, ih (i+1) (by simp only [List.length_cons] at room; omega)]

theorem generate_eq (m : Wasm.Module) (depth : Nat) :
    generate m depth = (do stubPass m; functions m depth 0 m.funcs) := by
  rw [← pass_eq m depth 0 m.funcs.length m.funcs (by omega)]
  unfold generate stubPass
  simp only [bind_assoc, pure_bind]
  rfl

theorem functions_append (m : Wasm.Module) (depth i : Nat) (p q : List Wasm.Function) :
    functions m depth i (p ++ q) = (do
      functions m depth i p
      functions m depth (i+p.length) q) := by
  induction p generalizing i with
  | nil => simp only [List.nil_append, functions, pure_bind, List.length_nil, Nat.add_zero]
  | cons f fs ih =>
    simp only [List.cons_append, functions, ih, bind_assoc, List.length_cons]
    rw [show i+1+fs.length = i+(fs.length+1) by omega]

#print axioms generate_eq
#print axioms functions_append

def earlier (m : Wasm.Module) (depth i : Nat) : Build Unit := do
  stubPass m
  functions m depth 0 (m.funcs.take i)

def later (m : Wasm.Module) (depth i : Nat) :=
  functions m depth (i+1) (m.funcs.drop (i+1))

theorem generate_cut {m : Wasm.Module} {i : Nat} {fn : Wasm.Function}
    (depth : Nat) (lookup : m.funcs[i]? = some fn) :
    generate m depth = (do
      earlier m depth i
      compileFunction m (m.imports.length+i) fn depth
      later m depth i) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp lookup
  have split := List.take_append_drop i m.funcs
  rw [List.drop_eq_getElem_cons lt, eq] at split
  have decls := congrArg (functions m depth 0) split
  rw [functions_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt lt), Nat.zero_add,
    functions] at decls
  rw [generate_eq, ← decls]
  simp only [earlier, later, bind_assoc]

theorem build_bind {α β : Type} {x : Build α} {f : α → Build β} {b d : Builder} {y : β}
    (h : (x >>= f).run b = .ok (y, d)) :
    ∃ a c, x.run b = .ok (a, c) ∧ (f a).run c = .ok (y, d) := by
  rw [StateT.run_bind] at h
  cases hx : x.run b with
  | error msg => rw [hx] at h; contradiction
  | ok z =>
    obtain ⟨a, c⟩ := z
    rw [hx] at h
    exact ⟨a, c, rfl, h⟩

theorem function_pass {m : Wasm.Module} {i depth : Nat} {fn : Wasm.Function} {b d : Builder}
    (run : (generate m depth).run b = .ok ((), d)) (lookup : m.funcs[i]? = some fn) :
    ∃ a c, (earlier m depth i).run b = .ok ((), a) ∧
      (compileFunction m (m.imports.length+i) fn depth).run a = .ok ((), c) ∧
      (later m depth i).run c = .ok ((), d) := by
  rw [generate_cut depth lookup] at run
  obtain ⟨_, a, first, mid⟩ := build_bind run
  obtain ⟨_, c, this, last⟩ := build_bind mid
  exact ⟨a, c, first, this, last⟩

#print axioms generate_cut
#print axioms function_pass

end LeanExe.X86.Native
