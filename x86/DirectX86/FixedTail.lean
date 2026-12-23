module

public import DirectX86.FixedVariables

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

variable {S : List Sig} {Γ params : List Ty} {t result : Ty}

theorem tail (generate : {Δ : List Ty} → {a : Ty} → Expr S Δ a →
      List Slot → Nat → (Nat → Bool) → Program)
    (ok : ∀ {Δ a} (v : Expr S Δ a) slots base live, Code (generate v slots base live))
    (modes : List Mode) (h p0 out : Nat) (body : TailBody S params result Γ)
    (slots : List Slot) (base done next : Nat) :
    Code (body.codeWith generate modes h p0 out slots base done next) := by
  induction body generalizing slots base done next <;>
    simp only [TailBody.codeWith, x86_code, *]

theorem leaf (h : Nat) (emit : List Slot → Nat → (Nat → Bool) → Program)
    (all : ∀ slots base live, Code (emit slots base live))
    (v : Expr S Γ t) (slots : List Slot) (base : Nat) (live : Nat → Bool) :
    Code (ListFold.leafCode h emit v slots base live) := by
  cases v <;> first | exact all .. | exact var ..

theorem listFold {e : Elem} {captures : List Ty}
    (body : Expr S (ListFold.context e captures) (.elem e)) (h base : Nat)
    (emit : List Slot → Nat → (Nat → Bool) → Program)
    (all : ∀ slots base live, Code (emit slots base live)) :
    Code (ListFold.loopCode body h base emit) := by
  simp only [ListFold.loopCode, x86_code]
  exact tail _ (fun v => leaf h emit all v) ..

#print axioms tail
#print axioms listFold

end LeanExe.X86.Execution.Sim.Fixed
