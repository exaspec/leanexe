module

public import DirectX86.Visit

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

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}

structure ReturnsTo (c : Context e X) (i : Nat) (ty₀ : FuncType)
    (child : Site) (origin : Machine) (l : Locals) (prog : Program)
    (cs : List ControlFrame) : Prop where
  nest : Subsite child c.site
  budget : child.budget.toNat + c.debit = c.site.budget.toNat
  space : c.site.stackBytes ≤ child.stackBytes + c.debit
  success : ∀ {t : Store α} {vs : List Value} {z : Machine}, e.h.admits t.host → typed vs ty₀.results →
    Returned e.m c.view.image X child e.h origin t 0 vs z →
    (¬ i < e.m.imports.length → ExactVector X z.v child vs) →
    Quiet X z (Visit c t {l with values := vs.reverse ++ l.values} prog cs)
  failure : ∀ {t : Store α} {z : Machine} {status : UInt32}, e.h.admits t.host → status ≠ 0 →
    Returned e.m c.view.image X child e.h origin t status [] z →
    Quiet X z (Returned e.m c.view.image X c.site e.h c.origin t status [])

abbrev dest (c : Context e X) (first p : Nat) (ty₀ : FuncType) :=
  c.alloc.child first (needed ty₀) (p+16)

theorem cleanup_run
    (ops : CallSite e.m c.view c.size c.stop i first p q ty₀)
    (here : InFrame c.alloc t us (p+16) z)
    (ok : typed vs ty₀.results) (back : Returned e.m c.view.image X (dest c first p ty₀) e.h
      x t 0 vs z) (exactIf : ¬ i < e.m.imports.length → ExactVector X z.v (dest c first p ty₀) vs) :
    ∃ updated k, Travel c.view.image (c.size/8) (p+24) q us updated k ∧
      (∀ j, j < first → updated j = us j) ∧ ExactWords updated first vs := by
  have fit : vs.length ≤ needed ty₀ := by rw [typed.length ok]; exact Nat.le_max_right ..
  obtain ⟨a,b,pos,rfl,after⟩ := ops.results
  unfold cleanup at after
  split at after
  · have vals := ops.window.read here.1.cells back.results fit
    rw [← pos]
    exact after.results c.room ok vals
  next internal =>
    obtain ⟨_,rfl⟩ := after.pure
    rw [pos]
    exact ⟨us,0,Travel.same,fun _ _ => rfl,ops.window.exact_words here.1.cells
      (exactIf internal) fit⟩

theorem resume_call
    (ops : CallSite e.m c.view c.size c.stop i first p q ty₀)
    (caller : Paused c.alloc first (needed ty₀) ws x)
    (ok : typed vs ty₀.results) (admit : e.h.admits t.host)
    (back : Returned e.m c.view.image X (dest c first p ty₀) e.h x t 0 vs z)
    (exactIf : ¬ i < e.m.imports.length → ExactVector X z.v (dest c first p ty₀) vs) :
    ∃ updated, (∀ i, i < first → updated i = ws i) ∧ ExactWords updated first vs ∧
      Quiet X z (InFrame c.alloc t updated q) := by
  obtain ⟨_,_,bytes⟩ := ops.destination
  obtain ⟨us,here,same⟩ := caller.resume back admit
  obtain ⟨updated,k,moves,earlier,vals⟩ := cleanup_run ops here ok back exactIf
  refine ⟨updated,fun _ lt => (earlier _ lt).trans (same _ lt),vals,?_⟩
  refine Quiet.reaches (n := k+2) ?_ (P := InFrame c.alloc t updated q)
    (p := fun b w => InFrame c.alloc t updated q ⟨b,w,z.f⟩) (fun _ _ done => done)
  refine (here.testStatus bytes back.status).bind ?_
  rintro b w ⟨atPC,_⟩
  exact atPC.travel moves

theorem returns_to
    (ops : CallSite e.m c.view c.size c.stop i (c.view.frame.locals.length+ts.length) p q ty₀)
    (caller : Paused c.alloc (c.view.frame.locals.length+ts.length) (needed ty₀) ws x)
    (go : ContinueAt c ws base (ty₀.results.reverse ++ ts) prog cs q)
    (level : base ≤ ts.length) (vars : LocalsAt c.view ws l)
    (fit : Fits ws c.view.frame.locals.length ts l.values) :
    ReturnsTo c i ty₀ (dest c (c.view.frame.locals.length+ts.length) p ty₀) x l prog cs := by
  refine ⟨ops.window.nested c.alloc _,c.alloc.available,c.alloc.nested_space _ _ _,?_,?_⟩
  · intro t vs z admit ok back clean
    obtain ⟨updated,same,values,run⟩ := resume_call ops caller ok admit back clean
    intro β host
    exact (run host).mono fun _ here => go.resume vars level fit here ok values same
  · intro t z status admit bad back
    obtain ⟨_,_,bytes⟩ := ops.destination
    exact Quiet.reaches (caller.failed bytes back admit bad) (fun _ _ returned => returned)

#print axioms returns_to

end LeanExe.X86.Execution.Sim
