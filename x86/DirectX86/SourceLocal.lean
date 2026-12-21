module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {ty : ValueType} {v : Value}

theorem localGet (l : Locals) (i : Nat) : l.get i = (l.params ++ l.locals)[i]? := by
  by_cases left : i < l.params.length
  · rw [List.getElem?_append_left left]
    simp [left]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt left)]
    simp only [Locals.get,ite_eq_right left]
    split
    · rfl
    · exact (List.getElem?_eq_none (by omega)).symm

theorem putLocal (loc : typed (l.params ++ l.locals) ts) (hit : ts[i]? = some ty) (val : hasType v ty) :
    ∃ r, l.set? i v = some r ∧ typed (r.params ++ r.locals) ts ∧ r.values = l.values ∧
      r.params ++ r.locals = (l.params ++ l.locals).set i v := by
  have len : l.params.length + l.locals.length = ts.length := by
    simpa using (typed.length loc)
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
  have good := typed.set loc hit val
  by_cases left : i < l.params.length
  · rw [List.set_append_left _ _ left] at good ⊢
    exact ⟨{l with params := l.params.set i v},by simp [left],good,rfl,rfl⟩
  · rw [List.set_append_right _ _ (Nat.le_of_not_gt left)] at good ⊢
    have lt : i < l.params.length + l.locals.length := by omega
    exact ⟨{l with locals := l.locals.set (i-l.params.length) v},by simp [left,lt],good,rfl,rfl⟩

theorem Frame.put (loc : f.localTypes l) (hit : f.locals[i]? = some ty) (val : hasType v ty) :
    ∃ r, l.set? i v = some r ∧ f.localTypes r ∧ r.values = l.values ∧
      r.params ++ r.locals = (l.params ++ l.locals).set i v :=
  putLocal loc hit val

theorem Checks.localGet (hit : f.locals[i]? = some ty) :
    Checks e (n+1) f (.localGet i) [] [ty] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  have h : vs = base := args.nil
  subst vs
  obtain ⟨x,read,tx⟩ := typed.read loc hit
  rw [← Fuel.localGet] at read
  simp only [execOne.eq_def, read]
  exact .fall ok loc (Stack.push tx) (.single (.localGet read))

theorem Checks.localSet (hit : f.locals[i]? = some ty) :
    Checks e (n+1) f (.localSet i) [ty] [] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨v,eq,ty⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨r,put,keep,_,_⟩ := Frame.put loc hit ty
  simp only [execOne.eq_def,put]
  exact .fall ok keep Stack.empty (.single (.localSet put))

theorem Checks.localTee (hit : f.locals[i]? = some ty) :
    Checks e (n+1) f (.localTee i) [ty] [ty] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨v,eq,ty⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨r,put,keep,eq,_⟩ := Frame.put loc hit ty
  simp only [execOne.eq_def,put]
  exact .fall ok keep (by rw [eq]; exact args) (.single (.localTee put))

#print axioms Frame.put
#print axioms Checks.localTee

end LeanExe.X86.Execution.Fuel
