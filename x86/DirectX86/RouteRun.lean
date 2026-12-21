module

public import DirectX86.Land

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

def Advances (v : View) (m : Module) (ret n : Nat) (ws : Words) (p : Nat)
    (controls : List ControlFrame) (values : List Value) (prog : Program) :=
  ∃ us q k, Travel v.image n p q ws us (k+1) ∧
    (∀ i, i < v.frame.locals.length → us i = ws i) ∧ Running v m ret us controls values prog q

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}

theorem Running.br (h : Running v m ret ws controls values (.br i::prog) p)
    (room : v.slots ≤ n) :
    ∃ code cs xs, branchTarget? v.frame.results.length i controls values = some (code,cs,xs) ∧
      Advances v m ret n ws p cs xs code := by
  obtain ⟨_,_,_,_,_,scope,_,fit,pass⟩ := h
  obtain ⟨_,_,_,_,rfl,steps,_,_⟩ := pass.cons
  obtain ⟨t,found,code,_⟩ := steps.br
  obtain ⟨q,mark⟩ := scope.find found
  obtain ⟨tail,k,rfl,_,_,run⟩ := code.branch (ws := ws) room mark
  obtain ⟨_,_,_,branch,next⟩ := scope.land found mark fit
  exact ⟨_,_,_,branch,_,q,k,run,fun _ h => carry_locals h,next⟩

theorem Running.returned (h : Running v m ret ws controls values (.ret::prog) p)
    (room : v.slots ≤ n) :
    ∃ us k, Travel v.image n p ret ws us (k+1) ∧
      (∀ i, i < v.frame.locals.length → us i = ws i) ∧
      Fits us v.frame.locals.length v.frame.results.reverse (values.take v.frame.results.length) := by
  obtain ⟨_,_,_,_,_,scope,_,fit,pass⟩ := h
  obtain ⟨_,_,_,_,rfl,steps,_,_⟩ := pass.cons
  obtain ⟨tail,k,rfl,_,_,run⟩ := steps.ret.1.branch (ws := ws) room scope.result
  refine ⟨_,k,run,fun _ h => carry_locals h,?_⟩
  have result := carry_fit (target := rootTarget v) (rest := tail) (f := v.frame) fit
    (saved := []) .nil rfl
  simpa only [rootTarget, List.length_reverse,List.append_nil] using result

theorem condition {word : UInt64} {value : Value} (h : Encodes .i32 word value) :
    ∃ x, value = .i32 x ∧ Dispatch.Represents word.toBitVec (.i32 x) := by
  cases h
  exact ⟨_,rfl,by simp [Dispatch.Represents]⟩

theorem Running.br_if (h : Running v m ret ws controls values (.br_if i::prog) p)
    (room : v.slots ≤ n) :
    ∃ x vs, values = .i32 x :: vs ∧
      (x = 0 → Advances v m ret n ws p controls vs prog) ∧
      (x ≠ 0 → ∃ code cs xs,
        branchTarget? v.frame.results.length i controls vs = some (code,cs,xs) ∧
        Advances v m ret n ws p cs xs code) := by
  obtain ⟨_,_,_,_,_,scope,_,fit,pass⟩ := h
  obtain ⟨_,_,_,_,rfl,steps,check,join⟩ := pass.cons
  obtain ⟨t,s,_,_,_,_,_,found,_,test,_,_,_⟩ := steps.br_if
  obtain ⟨eq,level,_⟩ := test.exitIfZero
  subst_vars
  cases fit with
  | @cons _ _ value vs clean stack =>
    obtain ⟨x,rfl,value⟩ := condition clean
    obtain ⟨q,mark⟩ := scope.find found
    obtain ⟨tail,next,types,_,_,more,skip,go⟩ :=
      steps.conditional (ws := ws) (x := x) room found mark value
    refine ⟨x,vs,rfl,?_,?_⟩
    · intro zero
      exact ⟨_,_,2,skip zero,fun _ _ => rfl,_,_,_,_,_,scope,level,stack,.pass more check join⟩
    · intro nz
      obtain ⟨k,run⟩ := go nz
      rw [types] at stack
      obtain ⟨_,_,_,branch,next⟩ := scope.land found mark stack
      exact ⟨_,_,_,branch,_,q,k,run,fun _ h => carry_locals h,next⟩

#print axioms Running.br
#print axioms Running.br_if
#print axioms Running.returned

end LeanExe.X86.Native.Interval
