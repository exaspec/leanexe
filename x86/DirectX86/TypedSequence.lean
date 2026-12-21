module

public import DirectX86.TypedEscape

/-! Sequence typed passages. Only a normal exit executes the suffix. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem Landing.before {c : Continuation α} {out : Option (List ValueType)}
    (h : Landing st ps t stop ls pcs floor ys last out us pc c)
    (shallow : Shallow ls floor) (hold : Holds floor vs ys) :
    Landing st ps t stop ls pcs floor vs last out us pc c := by
  cases h with
  | done eq shape fit kept =>
    exact .done eq shape fit (fun j small => (hold j small).trans (kept j small))
  | jump h => exact .jump (h.before shallow hold)

theorem SegmentRun.subset {k : Nat}
    (path : SegmentRun m im e pos entry arity k n body pc off p ws us lim)
    (sub : ∀ i, .call i ∈ p → .call i ∈ q) :
    SegmentRun m im e pos entry arity k n body pc off q ws us lim := by
  intro X a b x w base bp low ptr balance start text ct bound reserve active
  obtain ⟨r, cover, backed⟩ := reserve
  exact path ct bound ⟨r, fun i h => cover i (sub _ h), backed⟩ active

theorem SegmentRun.thenRun {k : Nat} {xs : Words}
    (first : SegmentRun m im e pos entry arity k n body pc off p ws us lim)
    (second : SegmentRun m im e pos entry arity k n body last pc p us xs lim) :
    SegmentRun m im e pos entry arity k n body last off p ws xs lim := by
  intro X a b x w base bp low ptr balance start text ct bound reserve active
  exact (first ct bound reserve active).bind fun _ _ mid => second ct bound reserve mid

def Passage.straight (s : Fragment m im entry arity n body ps off ts p)
    (safe : floor ≤ s.floor) :
    Passage m im entry arity n body ps t stop ls floor off ts p :=
  ⟨s.last, some s.out, s.need, fun _ => true, s.packed, by
    intro pcs _ _ e pos lim children ws vs fit α fuel st host limit ends
    obtain ⟨us, ys, result, keep, eval, path⟩ := s.run children fit limit ends
    exact ⟨us, _, _, eval, .done rfl rfl result (fun j h => keep j (h.trans safe)), path⟩⟩

def Passage.append (a : Passage m im entry arity n body ps t stop ls floor off ts p)
    (shape : a.out = some ds)
    (b : Passage m im entry arity n body ps t stop ls floor a.last ds q) :
    Passage m im entry arity n body ps t stop ls floor off ts (p ++ q) :=
  ⟨b.last, b.out, a.need ++ b.need, fun pcs => a.check pcs && b.check pcs, Flat.append a.packed b.packed, by
    intro pcs checked shallow e pos lim children ws vs fit α fuel st host limit ends
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp checked
    rw [exec_append] at ends ⊢
    have ok : exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨us, dst, c, eval, result, path⟩ := a.run left shallow (e := e) (pos := pos) (lim := lim)
      (fun j f h => children j f (List.mem_append_left _ h)) fit limit ok
    rw [eval] at ends ⊢
    have first : SegmentRun m im e pos entry arity ps.length n body dst off (a.need ++ b.need) ws us lim :=
      SegmentRun.subset path (fun i h => List.mem_append_left _ h)
    cases result with
    | jump h =>
      cases h with
      | ret eq top => exact ⟨_, _, _, rfl, .jump (.ret eq top), first⟩
      | br found eq stack => exact ⟨_, _, _, rfl, .jump (.br found eq stack), first⟩
    | @done ds' ys eq mid stack hold =>
      subst dst
      cases Option.some.inj (mid.symm.trans shape)
      obtain ⟨xs, dst, result, actual, exit, path'⟩ := b.run right shallow (e := e) (pos := pos) (lim := lim)
        (fun j f h => children j f (List.mem_append_right _ h)) stack limit ends
      exact ⟨xs, dst, result, actual, exit.before shallow hold, SegmentRun.thenRun first
        (SegmentRun.subset path' (fun i h => List.mem_append_right _ h))⟩⟩

#print axioms Passage.straight
#print axioms Passage.append

end LeanExe.X86.Native.Typed
