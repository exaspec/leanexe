module

public import DirectX86.BodyStep

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {view : View} {u : UInt64}

theorem LocalsAt.change (live : LocalsAt view ws l)
    (same : ∀ i, i < view.frame.locals.length → us i = ws i)
    (values : List Value) : LocalsAt view us {l with values} := by
  refine ⟨live.types,?_⟩
  intro i x read
  have lt := (List.getElem?_eq_some_iff.mp read).1
  change i < (l.params ++ l.locals).length at lt
  rw [typed.length live.types] at lt
  rw [Nat.zero_add,same _ lt]
  simpa only [Nat.zero_add] using live.read i _ read

theorem LocalsAt.above (live : LocalsAt view ws l) (ge : view.frame.locals.length ≤ i)
    (values : List Value) : LocalsAt view (put ws i u) {l with values} :=
  live.change (fun j lt => by simp [put,show j ≠ i by omega]) values

theorem LocalsAt.assign (live : LocalsAt view ws l) (atTy : view.frame.locals[i]? = some ty)
    (v : Encodes ty u val) :
    ∃ r, l.set? i val = some r ∧ r.values = l.values ∧ LocalsAt view (put ws i u) r := by
  have tv := encodes_type v
  obtain ⟨r,assigned,types,values,locals⟩ := Fuel.putLocal live.types atTy tv
  refine ⟨r,assigned,values,types,?_⟩
  intro j x read
  rw [locals,List.getElem?_set] at read
  rw [Nat.zero_add,put]
  by_cases hit : j = i
  · subst j
    have len := typed.length live.types
    have lt := (List.getElem?_eq_some_iff.mp atTy).1
    simp [len,lt] at read
    subst x
    rw [ite_eq_left rfl,← v.word]
    exact tv.represents
  · rw [ite_eq_right hit]
    have old := live.read j x (by simpa [hit,Ne.symm hit] using read)
    simpa only [Nat.zero_add] using old

theorem Progress.travel (start : StateAt c st l ts ws p y)
    (step : Advances c op st l st r) (height : base ≤ rs.length)
    (travel : Travel c.view.image (c.size/8) p q ws us n)
    (vars : LocalsAt c.view us r) (fit : Fits us c.view.frame.locals.length rs r.values)
    (keep : Intact c.view.frame.locals.length base ws us) :
    Progress c op st l ws base rs q y := by
  refine .next step height ?_
  exact Quiet.reaches (start.here.travel travel)
    fun _ _ hit => ⟨us,keep,hit,vars,fit⟩

theorem StateAt.push (start : StateAt c st l ts ws p y) (height : base ≤ ts.length)
    (step : Advances c op st l st {l with values := val::l.values})
    (travel : Travel c.view.image (c.size/8) p q ws
      (put ws (c.view.frame.locals.length+ts.length) u) n)
    (enc : Encodes ty u val) : Progress c op st l ws base (ty::ts) q y := by
  refine Progress.travel start step (Nat.le_succ_of_le height) travel
    (start.vars.above (Nat.le_add_right ..) _) (start.fit.push enc) ?_
  intro j lt
  rw [put,ite_eq_right (by omega)]

#print axioms LocalsAt.assign
#print axioms StateAt.push

end LeanExe.X86.Execution.Sim
