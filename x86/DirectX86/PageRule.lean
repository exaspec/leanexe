module

public import DirectX86.GrowRun
public import DirectX86.GlobalRule
public import DirectX86.SourcePages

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

theorem Progress.write {u : UInt64}
    (vars : LocalsAt c.view ws l) (tail : Fits ws c.view.frame.locals.length ts vs)
    (level : base ≤ ts.length)
    (step : Advances c op st l t {l with values := val::vs})
    (enc : Encodes ty u val)
    (run : Quiet X y (InFrame c.alloc t
      (put ws (c.view.frame.locals.length + ts.length) u) q)) :
    Progress c op st l ws base (ty::ts) q y := by
  refine .next step (Nat.le_succ_of_le level) (run.mono ?_)
  intro z here
  refine ⟨_,?_,here,vars.above (Nat.le_add_right ..) _,tail.push enc⟩
  intro i lt
  rw [put,ite_eq_right (by omega)]

theorem Handles.memorySize : Handles c .memorySize := by
  rintro base ts rs a b st ⟨ps,ls,vs⟩ ws y seen level start
  simp only [plain] at seen
  split at seen
  · have := seen.run
    contradiction
  · obtain ⟨_,_,read,endAt⟩ := seen.split (pages_t _ _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := endAt.pure
    refine Progress.write start.vars start.fit level ?_ (.i32 st.mem.pages.toUInt32)
      (start.here.pageCount read rfl c.room)
    intro prog cs calls
    have eq : sizeValue e.m.memIs64 st.mem.pages = Value.i32 st.mem.pages.toUInt32 := by
      rw [e.is32]; rfl
    rw [← eq]
    exact .memorySize

theorem grow (present : e.m.memory.isSome)
    (consume : Seen c.view (Native.consume base ts [.i32]) a ps d)
    (run : Seen c.view (Native.pages (c.view.frame.locals.length + ts.length - 1) true) d () b)
    (start : StateAt c st l ts ws a.code.size y) :
    Progress c .memoryGrow st l ws base ts b.code.size y := by
  obtain ⟨rfl,level,rfl⟩ := consume.consume
  simp only [List.length_append,List.length_singleton,Nat.add_comm 1,← Nat.add_assoc,
    Nat.add_sub_cancel] at run
  cases l with
  | mk locals₀ locals₁ vs =>
    have fit : Fits _ _ (.i32::ps) vs := start.fit
    cases fit with
    | @cons _ _ v rest enc tail =>
      obtain ⟨delta,rfl⟩ := Fuel.type_i32 (encodes_type enc)
      have ok : e.good st := ⟨start.here.1.data.toShape,start.here.1.admits⟩
      have yes (le : st.mem.pages + delta.toNat ≤ capacity e.m) :
          st.mem.grow delta (st.memoryCap e.m 0) =
            some ({st.mem with pages := st.mem.pages+delta.toNat},st.mem.pages) := by
        rw [ok.1.growth present,Mem.grow,ite_eq_left le]
      have machine := start.here.grow run rfl c.room delta enc.word.symm
        (fun fits => (ok.grow present (yes fits)).1)
      dsimp only at machine
      by_cases fits : st.mem.pages + delta.toNat ≤ capacity e.m
      · rw [ite_eq_left fits,ite_eq_left fits] at machine
        exact Progress.write start.vars tail level
          (fun _ _ _ => .memoryGrowSuccess (yes fits)) (.i32 _) machine
      · have failed : st.mem.grow delta (st.memoryCap e.m 0) = none := by
          rw [ok.1.growth present,Mem.grow,ite_eq_right fits]
        rw [ite_eq_right fits,ite_eq_right fits] at machine
        exact Progress.write start.vars tail level
          (fun _ _ _ => .memoryGrowFailure failed) (.i32 _) machine

theorem Handles.memoryGrow : Handles c .memoryGrow := by
  intro base ts rs a b st l ws y seen level start
  simp only [plain] at seen
  split at seen
  · have := seen.run
    contradiction
  next present =>
    obtain ⟨_,_,take,rest⟩ := seen.split (consume_t _ _ _)
      (fun _ => Stays.bind (pages_t _ _) (fun _ => ret _))
    obtain ⟨_,_,act,endAt⟩ := rest.split (pages_t _ _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := endAt.pure
    exact grow (by cases h : e.m.memory <;> simp [h] at present ⊢) take act start

#print axioms Handles.memorySize
#print axioms Handles.memoryGrow

end LeanExe.X86.Execution.Sim
