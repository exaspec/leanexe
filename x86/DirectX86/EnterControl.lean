module

public import DirectX86.RouteRun

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}
variable {pa ra : Nat} {ps rs : Stack} {yes no : Program}

theorem frame_eq {kind : ControlKind} (pa0 : pa = 0) (arity : ra = rs.length) :
    (⟨kind,pa,ra,code,prog,values.drop pa⟩ : ControlFrame) =
      frame kind rs.reverse code prog values := by
  simp [frame,pa0,arity]

theorem Running.block (h : Running v m ret ws controls values
    (.block pa ra code ps rs :: prog) p) :
    Running v m ret ws (⟨.block,pa,ra,code,prog,values.drop pa⟩::controls) values code p := by
  obtain ⟨_,_,_,_,_,scope,level,fit,pass⟩ := h
  obtain ⟨_,_,_,_,rfl,steps,check,join⟩ := pass.cons
  obtain ⟨pa0,_,arity,_,_,_,_,_,fresh,body,mark,after⟩ := steps.block
  rw [frame_eq pa0 arity, ← fresh.fresh.2]
  have next := Remainder.pass after check join
  rw [mark.mark.2] at next
  exact ⟨_,_,_,_,_,.block scope level fit mark.mark.1 next,
    Nat.le_refl _,fit,body.remainder (.inl rfl)⟩

theorem Running.loop (h : Running v m ret ws controls values
    (.loop pa ra code ps rs :: prog) p) :
    Running v m ret ws (⟨.loop,pa,ra,code,prog,values.drop pa⟩::controls) values code p := by
  obtain ⟨_,_,_,_,_,scope,level,fit,pass⟩ := h
  obtain ⟨_,_,_,_,rfl,steps,check,join⟩ := pass.cons
  obtain ⟨pa0,_,arity,_,_,_,_,_,fresh,mark,body,after⟩ := steps.loop
  rw [frame_eq pa0 arity, ← fresh.fresh.2]
  have restart := body.remainder (.inl rfl)
  rw [mark.mark.2] at restart
  exact ⟨_,_,_,_,_,.loop scope level fit mark.mark.1 restart (.pass after check join),
    Nat.le_refl _,fit,restart⟩

theorem Running.iff (h : Running v m ret ws controls values
    (.iff pa ra yes no ps rs :: prog) p) (room : v.slots ≤ n) :
    ∃ x vs, values = .i32 x :: vs ∧
      let body := if x ≠ 0 then yes else no
      Advances v m ret n ws p
        (⟨.block,pa,ra,body,prog,vs.drop pa⟩::controls) vs body := by
  obtain ⟨_,_,_,_,_,scope,_,fit,pass⟩ := h
  obtain ⟨_,_,_,_,rfl,steps,check,join⟩ := pass.cons
  obtain ⟨pa0,_,arity,_,_,_,_,_,_,_,_,_,_,_,_,get₁,get₂,test,left,skip,mark₁,right,mark₂,rest⟩ :=
    steps.iff
  obtain ⟨eq,level,_⟩ := test.exitIfZero
  rw [eq] at fit
  cases fit with
  | @cons _ _ value vs clean stack =>
    obtain ⟨x,rfl,value⟩ := condition clean
    obtain ⟨_,_,act⟩ := test.test (ws := ws) room mark₁.mark.1 value
    rw [get₂.fresh.2,get₁.fresh.2] at act
    have next := Remainder.pass rest check join
    rw [mark₂.mark.2] at next
    refine ⟨x,vs,rfl,?_⟩
    dsimp only
    rw [frame_eq pa0 arity]
    by_cases nz : x ≠ 0
    · rw [ite_eq_left nz]
      rw [ite_eq_right nz] at act
      unfold jump at skip
      exact ⟨_,_,2,act,fun _ _ => rfl,_,_,_,_,_,
        .block scope level stack mark₂.mark.1 next, Nat.le_refl _,stack,
        left.remainder (.inr ⟨_,skip.rel.1,mark₂.mark.1⟩)⟩
    · rw [ite_eq_right nz]
      rw [ite_eq_left (not_not.mp nz)] at act
      have resume := right.remainder (.inl rfl)
      rw [mark₁.mark.2] at resume
      exact ⟨_,_,2,act,fun _ _ => rfl,_,_,_,_,_,
        .block scope level stack mark₂.mark.1 next, Nat.le_refl _,stack,resume⟩

#print axioms Running.block
#print axioms Running.loop
#print axioms Running.iff

end LeanExe.X86.Native.Interval
