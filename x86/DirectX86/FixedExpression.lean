module

public import DirectX86.FixedTail

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

variable {S : List Sig} {Γ params : List Ty} {t result : Ty}

set_option maxHeartbeats 1800000 in
@[x86_code] theorem expression (h : Nat) (slots : List Slot) (base : Nat) (live : Nat → Bool)
    (pool : Bytes.LiteralPool) (v : Expr S Γ t) :
    Code (v.code (pool := pool) h slots base live) := by
  induction v generalizing slots base live with
  | bytesLiteral bs =>
    rw [Expr.code]
    cases Bytes.literalOffset pool.values bs <;> simp only [x86_code]
  | treeNode _ reuse _ _ _ _ _ _ _ _ =>
    cases reuse <;> simp only [Expr.code, x86_code, *]
  | listFold args body _ ih =>
    simp only [Expr.code, x86_code, *]
    exact listFold _ _ _ _ ih
  | loop => simp only [Expr.code, loopCode, x86_code, *]
  | fold => simp only [Expr.code, loopCode, getCode, x86_code, *]
  | get => simp only [Expr.code, getCode, x86_code, *]
  | _ => simp only [Expr.code, x86_code, *]

@[x86_code] theorem masked (h : Nat) (slots : List Slot) (base live : Nat)
    (pool : Bytes.LiteralPool) (v : Expr S Γ t) : Code (v.codeMask h slots base live pool) := by
  rw [Expr.codeMask_eq]
  exact expression ..

@[x86_code] theorem tailMasked (modes : List Mode) (h p0 out : Nat) (b : TailBody S params result Γ)
    (slots : List Slot) (base done next : Nat) (pool : Bytes.LiteralPool) :
    Code (b.codeMask modes h p0 out slots base done next pool) := by
  rw [TailBody.codeMask_eq, TailBody.code]
  exact tail _ (fun _ _ _ _ => expression ..) ..

#print axioms expression
#print axioms tailMasked

end LeanExe.X86.Execution.Sim.Fixed
