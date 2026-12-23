module

public import DirectX86.CallPeak

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b : Source α} {h : Host α}
    {i n k : Nat} {st t : Store α} {args : List Value} {xs : List (Request α)}
    {out : ObservableOutcome} {ks : List StepKind}

variable {X : _root_.X86.Demo.Setting} {s : Site} {x : Machine}

theorem Peak.fits (p : Peak m im h i st args n xs t out) :
    Completes m im h i st args k xs t out ↔ n ≤ k := by
  refine ⟨p.least,fun le => ?_⟩
  obtain ⟨a,b,start,path,last,done⟩ := p.completes
  exact ⟨a,b,start,path.weaken le,last,done⟩

theorem Peak.rejected (p : Peak m im h i st args n xs t out)
    (entry : beginCall m im h.env i st args a) :
    (∃ ys u, List.IsPrefix ys xs ∧ Stopped m im k a ys u) ↔ k < n := by
  constructor
  · rintro ⟨_,_,_,stopped⟩
    apply Nat.lt_of_not_ge
    intro enough
    obtain ⟨_,_,first,path,last,_⟩ := p.fits.mpr enough
    cases entry.unique first
    exact path.no_stop last stopped
  intro short
  obtain ⟨_,b,first,path,last,same⟩ := p.completes
  cases entry.unique first
  exact (path.cut k).resolve_left fun paid =>
    Nat.not_le_of_gt short (p.least ⟨a,b,entry,paid,last,same⟩)

theorem Peak.reserved (p : Peak m im h i st args n xs t out)
    (room : min n s.budget.toNat ≤ s.stackBytes) : Reserved m im s h.env i st args := by
  rcases Nat.le_total n s.budget.toNat with le | le
  · rw [Nat.min_eq_left le] at room
    exact p.completes.reserved room
  · rw [Nat.min_eq_right le] at room
    exact fun _ _ _ _ path => Nat.le_trans path.fits room

theorem Peak.run (p : Peak m im h i st args n xs t out)
    (all : Implements m im) (resolved : h.resolved m) (stable : h.stable X)
    (responsive : h.responsive m im X) (start : Start m im X s h i st args x)
    (atPC : ∃ off, im.entries[i]? = some off ∧ x.a.rip = Dispatch.pc s.code off)
    (room : min n s.budget.toNat ≤ s.stackBytes) :
    if n ≤ s.budget.toNat then
      Runs X (callbackAt m im X s h n) (matchesResult m im X s h x t out) xs x
    else
      ∃ a ys u, beginCall m im h.env i st args a ∧ List.IsPrefix ys xs ∧
        Stopped m im s.budget.toNat a ys u ∧
        Runs X (callback m im X s h) (Returned m im X s h x u 4 []) ys x := by
  split
  next le =>
    rw [Nat.min_eq_left le] at room
    exact p.completes.runs all resolved stable responsive start atPC le room
  next short =>
    obtain ⟨a,entry,_,sim⟩ := all h X s x i st args resolved stable responsive start atPC
      (p.reserved room)
    obtain ⟨ys,u,part,over⟩ := (p.rejected entry).mpr (Nat.lt_of_not_ge short)
    exact ⟨a,ys,u,entry,part,over,sim.exhaust _ _ over⟩

#print axioms Peak.rejected
#print axioms Peak.run

end LeanExe.X86.Execution
