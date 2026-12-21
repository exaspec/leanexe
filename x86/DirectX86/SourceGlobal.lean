module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {ty : ValueType} {mutable : Bool} {v : Value}

theorem find_global {ids : List Nat} {id : Nat} (uniq : (ids.take n).Nodup)
    (lt : i < n) (hit : ids[i]? = some id) : ids.findIdx? (· = id) = some i := by
  induction ids generalizing i n with
  | nil => simp at hit
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.findIdx?_cons]
      cases i with
      | zero => cases hit; simp
      | succ i =>
        rw [List.take_succ_cons,List.nodup_cons] at uniq
        have read : xs[i]? = some id := hit
        have bound : i < n := Nat.lt_of_succ_lt_succ lt
        have mem : id ∈ xs.take n :=
          List.mem_of_getElem? (show (xs.take n)[i]? = some id by
            rw [List.getElem?_take,ite_eq_left bound,read])
        have diff : x ≠ id := fun eq => uniq.1 (eq ▸ mem)
        simp [diff,ih uniq.2 bound read]

theorem canonical (shape : Shape e.m st) (lt : i < e.m.globals.length) :
    canonicalGlobalIndex (e.store st) i = i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [canonicalGlobalIndex]
    change (match st.globalIds[i+1]? with
      | some id => (st.globalIds.findIdx? (· = id)).getD (i+1)
      | none => i+1) = _
    split
    next id hit => rw [find_global shape.distinct lt hit]; rfl
    · rfl

theorem globalType
    (hit : (Encoding.Spec.Validity.globalTypes e.m)[i]? = some (ty,mutable)) :
    i < e.m.globals.length ∧
      (e.m.globals.map (fun g => g.declaredType.getD .i32))[i]? = some ty := by
  rw [Encoding.Spec.Validity.globalTypes,List.getElem?_map] at hit
  obtain ⟨decl,read,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨(List.getElem?_eq_some_iff.mp read).choose,by rw [List.getElem?_map,read]; rfl⟩

def replace (st : Store α) (i : Nat) (v : Value) :=
  {st with globals := ⟨st.globals.globals.set i v⟩}

theorem Env.good.replace (ok : e.good st)
    (hit : (Encoding.Spec.Validity.globalTypes e.m)[i]? = some (ty,mutable)) (val : hasType v ty) :
    e.good (replace st i v) := by
  obtain ⟨shape,admits⟩ := ok
  exact ⟨⟨shape.distinct,shape.types.set (globalType hit).2 val,shape.limit,shape.growth,
    shape.unused⟩,admits⟩

theorem Checks.globalGet
    (hit : (Encoding.Spec.Validity.globalTypes e.m)[i]? = some (ty,mutable)) :
    Checks e (n+1) f (.globalGet i) [] [ty] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  have h : vs = base := args.nil
  subst vs
  obtain ⟨lt,ty⟩ := globalType hit
  obtain ⟨x,read,tx⟩ := ok.1.types.read ty
  have small : globalAt? (e.store st) i = some x := by
    rw [globalAt?,canonical ok.1 lt]
    exact read
  simp only [execOne.eq_def,read]
  exact .fall ok loc (Stack.push tx) (.single (.globalGet small))

theorem Checks.globalSet
    (hit : (Encoding.Spec.Validity.globalTypes e.m)[i]? = some (ty,true)) :
    Checks e (n+1) f (.globalSet i) [ty] [] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨v,eq,val⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨lt,ty⟩ := globalType hit
  obtain ⟨x,read,_⟩ := ok.1.types.read ty
  have small : globalAt? (e.store st) i = some x := by
    rw [globalAt?,canonical ok.1 lt]
    exact read
  have set : setGlobal (e.store st) i v = e.store (replace st i v) := by
    rw [setGlobal,canonical ok.1 lt]
    rfl
  simp only [execOne.eq_def,read]
  refine Eval.fall (ok.replace hit val) loc Stack.empty (Path.single (kind := .instruction (.globalSet i)) ?_)
  unfold Env.active
  unfold replace at set
  rw [← set]
  exact .globalSet (by rw [small]; rfl)

#print axioms canonical
#print axioms Checks.globalSet

end LeanExe.X86.Execution.Fuel
