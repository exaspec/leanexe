module

public import DirectX86.SimpleStep
public import DirectX86.ReadNarrow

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

open Interval.Stays

theorem Handles.localGet (i : Nat) : Handles c (.localGet i) := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen height start
  simp only [plain] at seen
  split at seen
  next ty hit =>
    obtain ⟨_,_,load,rest⟩ := seen.split (loadA_t _) (by preserve; apply narrow_t)
    obtain ⟨_,_,narrow,rest⟩ := rest.split (narrow_t _) (by preserve)
    obtain ⟨_,_,save,endAt⟩ := rest.split (saveA_t _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := endAt.pure
    obtain ⟨u,read,ok⟩ := typed.read start.vars.types hit
    have rep := start.vars.read i u read
    rw [Nat.zero_add] at rep
    rw [← Fuel.localGet] at read
    exact start.push height (fun _ _ _ => .localGet read)
      (load.clean narrow save c.room ok rep) ok.encodes
  · have bad := seen.run
    contradiction

theorem assign (i : Nat) (isSet : Bool)
    (hit : c.view.frame.locals[i]? = some ty)
    (consume : Seen c.view (Native.consume base ts [ty]) a ps d)
    (write : Seen c.view (moveSlot i (c.view.frame.locals.length+ts.length-1)) d () b)
    (start : StateAt c st l ts ws a.code.size y) :
    Progress c (if isSet then .localSet i else .localTee i) st l ws base
      (if isSet then ps else ts) b.code.size y := by
  obtain ⟨rfl,level,rfl⟩ := consume.consume
  cases l with
  | mk pars ls vs =>
    have fit : Fits ws c.view.frame.locals.length (ty::ps) vs := start.fit
    cases fit with
    | @cons _ _ u us enc tail =>
      have below := (List.getElem?_eq_some_iff.mp hit).1
      obtain ⟨r,ok,eq,vars⟩ := start.vars.assign hit enc
      obtain ⟨n,act⟩ := write.move (ws := ws) c.room
      rw [show c.view.frame.locals.length + ([ty]++ps).length - 1 =
        c.view.frame.locals.length + ps.length by simp] at act
      have same : Intact c.view.frame.locals.length base ws
          (put ws i (ws (c.view.frame.locals.length + ps.length))) := by
        intro j lt
        rw [put,ite_eq_right (by omega)]
      cases isSet with
      | true =>
        exact Progress.travel start (r := {r with values := us}) (fun _ _ _ => .localSet ok)
          level act ⟨vars.types,vars.read⟩ (tail.keep (.inl below)) same
      | false =>
        refine Progress.travel start (r := r) (fun _ _ _ => .localTee ok)
          (Nat.le_succ_of_le level) act vars ?_ same
        rw [eq]
        exact start.fit.keep (.inl below)

theorem Handles.localSet (i : Nat) : Handles c (.localSet i) := by
  intro base ts rs a b st l ws y seen height start
  simp only [plain] at seen
  split at seen
  next ty hit =>
    obtain ⟨_,_,pop,rest⟩ := seen.split (consume_t _ _ _) (by preserve)
    obtain ⟨_,_,move,done⟩ := rest.split (move_t _ _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := done.pure
    exact assign i true hit pop move start
  · have bad := seen.run
    contradiction

theorem Handles.localTee (i : Nat) : Handles c (.localTee i) := by
  intro base ts rs a b st l ws y seen height start
  simp only [plain] at seen
  split at seen
  next ty hit =>
    obtain ⟨_,_,pop,rest⟩ := seen.split (consume_t _ _ _) (by preserve)
    obtain ⟨_,_,move,done⟩ := rest.split (move_t _ _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := done.pure
    exact assign i false hit pop move start
  · have bad := seen.run
    contradiction

#print axioms Handles.localGet
#print axioms Handles.localSet
#print axioms Handles.localTee

end LeanExe.X86.Execution.Sim
