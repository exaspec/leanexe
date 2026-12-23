module

public import DirectX86.BranchChoice
public import DirectX86.TypedSpan

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}

def Intact (k base : Nat) (ws us : Words) :=
  ∀ j, j < base → us (k+j) = ws (k+j)

theorem Intact.shorten (same : Intact k base ws us) (le : i ≤ base) : Intact k i ws us :=
  fun j lt => same j (Nat.lt_of_lt_of_le lt le)

theorem intact_fit (fit : Fits ws k s values) (eq : Intact k s.length ws us) :
    Fits us k s values := by
  induction fit with
  | nil => exact .nil
  | @cons ty ts x xs top tail ih =>
    refine .cons ?_ (ih (eq.shorten (Nat.le_succ _)))
    rwa [eq _ (Nat.lt_succ_self _)]

theorem extend_fit (fit : Fits ws k (carried ++ rest) values) (old : Fits us k saved below)
    (words : ∀ j, j < carried.length → us (k+saved.length+j) = ws (k+rest.length+j)) :
    Fits us k (carried ++ saved) (values.take carried.length ++ below) := by
  induction carried generalizing values with
  | nil => exact old
  | cons ty ts ih =>
    cases fit with
    | cons top tail =>
      simp only [List.length_cons, List.take_succ_cons, List.cons_append]
      refine .cons ?_ (ih tail fun j lt => words _ (Nat.lt_succ_of_lt lt))
      change Encodes ty (ws (k+(ts ++ rest).length)) _ at top
      simp only [List.length_append] at top ⊢
      rw [Nat.add_comm ts.length saved.length, ← Nat.add_assoc, words _ (Nat.lt_succ_self _),
        Nat.add_assoc, Nat.add_comm rest.length ts.length]
      exact top

theorem carry_intact {f : Frame} (h : target.height = base) :
    Intact f.locals.length base ws (carry f target rest ws) := by
  intro j bound
  simp only [carry,moved]
  rw [ite_eq_right (by omega)]

theorem carry_locals {f : Frame} (h : i < f.locals.length) :
    carry f target rest ws i = ws i := by
  simp only [carry,moved]
  rw [ite_eq_right (by omega)]

theorem carry_fit {f : Frame} (fit : Fits ws f.locals.length (target.carried ++ rest) values)
    (old : Fits ws f.locals.length saved below) (h : target.height = saved.length) :
    Fits (carry f target rest ws) f.locals.length (target.carried ++ saved)
      (values.take target.carried.length ++ below) := by
  refine extend_fit fit (intact_fit old (carry_intact h)) ?_
  intro j lt
  simp only [carry,moved,h]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

#print axioms carry_fit

end LeanExe.X86.Native.Interval
