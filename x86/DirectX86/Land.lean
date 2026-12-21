module

public import DirectX86.Scopes

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}

theorem LabelAt.unique {l : Nat} (left : LabelAt v l p) (right : LabelAt v l q) : p = q :=
  Option.some.inj (Option.some.inj (left.symm.trans right))

theorem Scopes.land (h : Scopes v m ret ws targets controls base expected stop)
    (found : targets[i]? = some target) (label : LabelAt v target.label q)
    (fit : Fits ws v.frame.locals.length (target.carried ++ rest) values) :
    ∃ code cs xs,
      branchTarget? v.frame.results.length i controls values = some (code,cs,xs) ∧
      Running v m ret (carry v.frame target rest ws) cs xs code q := by
  induction h generalizing i with
  | root mark =>
    cases i with
    | succ => cases found
    | zero =>
      cases found
      have eq := label.unique mark
      subst q
      refine ⟨[],[],values.take v.frame.results.length,rfl,_,_,_,_,_,.root mark,
        Nat.zero_le _,?_,.endAt⟩
      have result := carry_fit fit (saved := []) .nil rfl
      simpa only [rootTarget, List.length_reverse, List.append_nil] using result
  | @block targets controls base expected stop l p saved results below code prog
      outer height words mark resume ih =>
    cases i with
    | succ n => exact ih found
    | zero =>
      cases found
      have eq := label.unique mark
      subst q
      have ready := carry_fit fit words rfl
      have same := carry_intact (ws := ws) (f := v.frame) (rest := rest)
        (target := ⟨l,saved.length,results⟩) (base := saved.length) rfl
      refine ⟨prog,controls,values.take results.length ++ below,rfl,_,_,_,_,_,
        outer.keep (same.shorten height),?_,ready,resume⟩
      rw [List.length_append]; omega
  | @loop targets controls base expected stop l p start saved results below code prog
      outer height words mark restart resume ih =>
    cases i with
    | succ n => exact ih found
    | zero =>
      cases found
      have eq := label.unique mark
      subst q
      have ready := carry_fit fit words rfl
      have same := carry_intact (ws := ws) (f := v.frame) (rest := rest)
        (target := ⟨l,saved.length,[]⟩) (base := saved.length) rfl
      exact ⟨code,_,below,rfl,_,_,_,_,_,.loop (outer.keep (same.shorten height))
        height ready mark restart resume, Nat.le_refl _, ready, restart⟩

theorem Scopes.exit {c : ControlFrame}
    (h : Scopes v m ret ws targets (c::controls) base expected stop)
    (fit : Fits ws v.frame.locals.length expected values) :
    c.kind.isThrowing = false ∧ Running v m ret ws controls
      (values.take c.resultArity ++ c.belowStack) c.continuation stop := by
  cases h with
  | block outer height words _ resume | loop outer height words _ _ resume =>
    refine ⟨rfl, _,_,_,_,_,outer,?_,extend_fit fit words (fun _ _ => rfl),resume⟩
    rw [List.length_append]
    omega

theorem Running.exit {c : ControlFrame} (h : Running v m ret ws (c::controls) values [] p) :
    ∃ q k, c.kind.isThrowing = false ∧ Travel v.image n p q ws ws k ∧
      Running v m ret ws controls (values.take c.resultArity ++ c.belowStack) c.continuation q := by
  obtain ⟨_,_,_,_,_,scope,_,fit,pass⟩ := h
  obtain ⟨rfl,join⟩ := pass.nil
  obtain ⟨ok,resume⟩ := scope.exit fit
  obtain ⟨k,travel⟩ := join.travel (n := n) (ws := ws)
  exact ⟨_,k,ok,travel,resume⟩

theorem Running.finish (h : Running v m ret ws [] values [] p) :
    Fits ws v.frame.locals.length v.frame.results.reverse values ∧ Join v p ret := by
  obtain ⟨_,_,_,_,_,scope,_,fit,pass⟩ := h
  obtain ⟨rfl,join⟩ := pass.nil
  cases scope
  exact ⟨fit,join⟩

#print axioms Scopes.land
#print axioms Running.exit
#print axioms Running.finish

end LeanExe.X86.Native.Interval
