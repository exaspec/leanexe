module

public import DirectX86.FrameGlobal
public import DirectX86.LocalState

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

theorem Quiet.mono {P Q : Machine → Prop} (run : Quiet X y P)
    (after : ∀ z, P z → Q z) : Quiet X y Q :=
  fun _ host => (run host).mono after

theorem global_info {decl : GlobalDecl} (hit : e.m.globals[i]? = some decl) :
    (liftM (Native.globalType decl) : Build ValueType) = pure (decl.declaredType.getD .i32) ∧
    (Encoding.Spec.Validity.globalTypes e.m)[i]? =
      some (decl.declaredType.getD .i32,decl.isMut) := by
  constructor
  · cases e.valid.globals _ (List.mem_of_getElem? hit) <;> rfl
  · rw [Encoding.Spec.Validity.globalTypes,List.getElem?_map,hit]
    rfl

theorem Handles.globalGet (i : Nat) : Handles c (.globalGet i) := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen level start
  simp only [plain] at seen
  split at seen
  next decl hit =>
    obtain ⟨lift,ty⟩ := global_info hit
    rw [lift,pure_bind] at seen
    obtain ⟨_,_,read,endAt⟩ := seen.split (global_t _ _ _ _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := endAt.pure
    obtain ⟨lt,t⟩ := Fuel.globalType ty
    have data := start.here.1.data
    obtain ⟨v,found,ok⟩ := data.types.read t
    have src : globalAt? (e.store st) i = some v := by
      rw [globalAt?,Fuel.canonical data.toShape lt]
      exact found
    refine .next (t := st) (r := ⟨ps,ls,v::vs⟩) (fun _ _ _ => .globalGet src)
      (Nat.le_succ_of_le level) ?_
    refine Quiet.mono (start.here.getGlobal read rfl c.room found ok) ?_
    intro z here
    refine ⟨_,?_,here,start.vars.above (Nat.le_add_right ..) _,start.fit.push ok.encodes⟩
    intro j lt
    rw [put,ite_eq_right (by omega)]
  · have bad := seen.run
    contradiction

theorem set_global (i : Nat) {decl : GlobalDecl} (hit : e.m.globals[i]? = some decl)
    (mutable : decl.isMut = true)
    (consume : Seen c.view (Native.consume base ts [decl.declaredType.getD .i32]) a rs d)
    (op : Seen c.view (Native.global i (c.view.frame.locals.length+ts.length-1)
      true (decl.declaredType.getD .i32)) d () b)
    (start : StateAt c st l ts ws a.code.size y) :
    Progress c (.globalSet i) st l ws base rs b.code.size y := by
  obtain ⟨rfl,level,rfl⟩ := consume.consume
  have ty := (global_info hit).2
  rw [mutable] at ty
  obtain ⟨lt,t⟩ := Fuel.globalType ty
  have good : e.good st := ⟨start.here.1.data.toShape,start.here.1.admits⟩
  obtain ⟨old,found,_⟩ := good.1.types.read t
  have src : globalAt? (e.store st) i = some old := by
    rw [globalAt?,Fuel.canonical good.1 lt]
    exact found
  cases l with
  | mk ps ls vs =>
    have fit : Fits _ _ (decl.declaredType.getD .i32::rs) vs := start.fit
    cases fit with
    | @cons _ _ v rest enc tail =>
      have value := encodes_type enc
      have set : setGlobal (e.store st) i v = e.store (Fuel.replace st i v) := by
        rw [setGlobal,Fuel.canonical good.1 lt]
        rfl
      refine .next (t := Fuel.replace st i v) (r := ⟨ps,ls,rest⟩) ?_ level ?_
      · intro prog cs calls
        unfold ActiveConfig
        rw [← set]
        exact .globalSet (by rw [src]; rfl)
      · simp only [List.length_append,List.length_singleton,Nat.add_comm 1,
          ← Nat.add_assoc,Nat.add_sub_cancel] at op
        have shape := (good.replace ty value).1
        refine Quiet.mono (start.here.setGlobal op rfl c.room lt shape ?_) ?_
        · rw [← enc.word]
          exact value.represents
        · exact fun z here => ⟨_,fun _ _ => rfl,here,⟨start.vars.types,start.vars.read⟩,tail⟩

theorem Handles.globalSet (i : Nat) : Handles c (.globalSet i) := by
  intro base ts rs a b st l ws y seen _ start
  simp only [plain] at seen
  split at seen
  next decl hit =>
    split at seen
    next mutable =>
      rw [(global_info hit).1,pure_bind] at seen
      obtain ⟨_,_,consume,rest⟩ := seen.split (consume_t _ _ _)
        (fun _ => Stays.bind (global_t _ _ _ _) (fun _ => ret _))
      obtain ⟨_,_,op,last⟩ := rest.split (global_t _ _ _ _) (fun _ => ret _)
      obtain ⟨rfl,rfl⟩ := last.pure
      exact set_global i hit mutable consume op start
    · have bad := seen.run
      contradiction
  · have bad := seen.run
    contradiction

#print axioms Handles.globalGet
#print axioms Handles.globalSet

end LeanExe.X86.Execution.Sim
