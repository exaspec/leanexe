module

public import DirectX86.Remainder

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

def rootTarget (v : View) : Target := ⟨v.frame.returned, 0, v.frame.results.reverse⟩

def frame (kind : ControlKind) (results : Stack) (code prog : Program)
    (below : List Value) : ControlFrame :=
  ⟨kind,0,results.length,code,prog,below⟩

inductive Scopes (v : View) (m : Module) (ret : Nat) (ws : Words) :
    List Target → List ControlFrame → Nat → Stack → Nat → Prop where
  | root (label : LabelAt v v.frame.returned ret) :
      Scopes v m ret ws [rootTarget v] [] 0 v.frame.results.reverse ret
  | block {targets controls base expected stop l p} {saved results : Stack} {below code prog}
      (outer : Scopes v m ret ws targets controls base expected stop)
      (height : base ≤ saved.length)
      (words : Fits ws v.frame.locals.length saved below)
      (label : LabelAt v l p)
      (resume : Remainder v m targets base expected stop (results ++ saved) prog p) :
      Scopes v m ret ws (⟨l,saved.length,results⟩ :: targets)
        (frame .block results code prog below :: controls) saved.length (results ++ saved) p
  | loop {targets controls base expected stop l p start} {saved results : Stack} {below code prog}
      (outer : Scopes v m ret ws targets controls base expected stop)
      (height : base ≤ saved.length)
      (words : Fits ws v.frame.locals.length saved below)
      (label : LabelAt v l start)
      (restart : Remainder v m (⟨l,saved.length,[]⟩::targets) saved.length (results ++ saved) p
        saved code start)
      (resume : Remainder v m targets base expected stop (results ++ saved) prog p) :
      Scopes v m ret ws (⟨l,saved.length,[]⟩ :: targets)
        (frame .loop results code prog below :: controls) saved.length (results ++ saved) p

def Running (v : View) (m : Module) (ret : Nat) (ws : Words)
    (controls : List ControlFrame) (values : List Value) (prog : Program) (p : Nat) : Prop :=
  ∃ targets base expected stop s,
    Scopes v m ret ws targets controls base expected stop ∧
    base ≤ s.length ∧ Fits ws v.frame.locals.length s values ∧
    Remainder v m targets base expected stop s prog p

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}

theorem Scopes.keep (h : Scopes v m ret ws targets controls base expected stop)
    (eq : Intact v.frame.locals.length base ws us) :
    Scopes v m ret us targets controls base expected stop := by
  induction h with
  | root label => exact .root label
  | block _ le fit label resume ih =>
    exact .block (ih (eq.shorten le)) le (intact_fit fit eq) label resume
  | loop _ le fit label restart resume ih =>
    exact .loop (ih (eq.shorten le)) le (intact_fit fit eq) label restart resume

theorem Scopes.result (h : Scopes v m ret ws targets controls base expected stop) :
    LabelAt v v.frame.returned ret := by
  induction h <;> assumption

theorem Scopes.find (h : Scopes v m ret ws targets controls base expected stop)
    (found : targets[i]? = some target) :
    ∃ p, LabelAt v target.label p := by
  induction h generalizing i with
  | root label =>
    cases i with
    | zero => cases found; exact ⟨_,label⟩
    | succ => cases found
  | block _ _ _ label _ ih | loop _ _ _ label _ _ ih =>
    cases i with
    | zero => cases found; exact ⟨_,label⟩
    | succ i => exact ih found

#print axioms Scopes.keep
#print axioms Scopes.find

end LeanExe.X86.Native.Interval
