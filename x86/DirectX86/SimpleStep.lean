module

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

theorem Handles.nop : Handles c .nop := by
  intro base ts rs a b st l ws y seen le start
  simp only [plain] at seen
  obtain ⟨rfl,rfl⟩ := seen.pure
  exact .next (fun _ _ _ => .nop) le (Quiet.same ⟨ws,fun _ _ => rfl,start⟩)

theorem Handles.drop : Handles c .drop := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen le ⟨atPC,vars,fit⟩
  simp only [plain] at seen
  split at seen
  next lt =>
    obtain ⟨rfl,rfl⟩ := seen.pure
    change Fits _ _ _ vs at fit
    cases fit with
    | nil => simp at lt
    | cons top tail =>
      refine .next (t := st) (r := ⟨ps,ls,_⟩) (fun _ _ _ => .drop) ?_ ?_
      · exact Nat.le_of_lt_succ lt
      · refine Quiet.same ⟨ws,fun _ _ => rfl,atPC,⟨vars.types,vars.read⟩,tail⟩
  · have bad := seen.run
    contradiction

theorem literal {u : UInt64}
    (seen : Seen c.view (do constant (c.view.frame.locals.length+ts.length) u
                            return ty::ts) a rs b)
    (height : base ≤ ts.length)
    (start : StateAt c st l ts ws a.code.size y)
    (step : Advances c op st l st {l with values := val::l.values})
    (enc : Encodes ty u val) : Progress c op st l ws base rs b.code.size y := by
  obtain ⟨_,_,set,tail⟩ := seen.split (Stays.constant_t _ _) (fun _ => Stays.ret _)
  obtain ⟨rfl,rfl⟩ := tail.pure
  exact start.push height step (set.constant c.room) enc

theorem Handles.const (u : UInt32) : Handles c (.const u) := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen height start
  exact literal seen height start (fun _ _ _ => .const) (.i32 u)

theorem Handles.constI64 (u : UInt64) : Handles c (.constI64 u) := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen height start
  exact literal seen height start (fun _ _ _ => .constI64) (.i64 u)

theorem Handles.f32Const (u : UInt32) : Handles c (.f32Const u) := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen height start
  exact literal seen height start (fun _ _ _ => .scalarFloat0 rfl) (.f32 u)

theorem Handles.f64Const (u : UInt64) : Handles c (.f64Const u) := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen height start
  exact literal seen height start (fun _ _ _ => .scalarFloat0 rfl) (.f64 u)

#print axioms Handles.drop
#print axioms Handles.f32Const

end LeanExe.X86.Execution.Sim
