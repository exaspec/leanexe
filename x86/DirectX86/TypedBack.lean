module

public import DirectX86.TypedFork

/-! Restart a loop from an arbitrary nested break. Its label takes no operands. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem Passage.loopRun {rs : List ValueType} {count : Nat}
    (a : Passage m im entry arity n body ps t stop (⟨ts,[]⟩ :: ls) ts.length off ts p)
    (safe : floor ≤ ts.length) (shape : Matches a.out (rs.reverse ++ ts)) (size : count = rs.length)
    (ok : a.check (off :: pcs) = true) (shallow : Shallow ls floor)
    (children : Ready m im e pos a.need lim) (fit : Fits ws ps.length ts vs)
    (limit : lim.allows fuel)
    (ends : execOne fuel m st (state ps ws vs) (.loop 0 count p [] rs) host ≠ .OutOfFuel) :
    ∃ us pc c, execOne fuel m st (state ps ws vs) (.loop 0 count p [] rs) host = c ∧
      Landing st ps t stop ls pcs floor vs a.last (some (rs.reverse ++ ts)) us pc c ∧
      SegmentRun m im e pos entry arity ps.length n body pc off a.need ws us lim := by
  induction fuel generalizing ws with
  | zero => exact False.elim (ends (by rw [execOne.eq_def]))
  | succ f ih =>
    rw [execOne_loop_succ (resultTypes := rs)] at ends ⊢
    have inner : exec f m st (state ps ws vs) p host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    have down := Depth.down limit (Nat.le_succ _)
    obtain ⟨us, dst, c, eval, result, path⟩ :=
      a.run ok (shallow.push safe) children fit down inner
    rw [eval] at ends ⊢
    cases result with
    | @done ds ys dest eq stack hold =>
      have same := shape ds eq
      subst ds
      have keep := hold ts.length (Nat.le_refl _)
      have total : ys.length = count+ts.length := by simp [stack.length, size]
      rw [fit.length, total, Nat.sub_self, Nat.add_sub_cancel, List.drop_zero] at keep
      have take : ys.take count ++ vs = ys := by rw [keep, List.take_append_drop]
      refine ⟨_, _, _, ?_, .done dest rfl stack (fun j small => hold j (small.trans safe)), path⟩
      simp [state, take]
    | jump jump =>
      cases jump with
      | ret dest enc => exact ⟨_, _, _, rfl, .jump (.ret dest enc), path⟩
      | @br j l xs found dest stack =>
        cases j with
        | succ j => exact ⟨_, _, _, rfl, .jump (.br (j := j) (l := l) found dest stack), path⟩
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst l
          change dst = off at dest
          subst dst
          simp only [List.length_nil, List.take_zero, List.nil_append, fit.length,
            Nat.sub_self, List.drop_zero] at stack
          have cont : execOne f m st (state ps us vs) (.loop 0 count p [] rs) host ≠ .OutOfFuel := by
            simpa only [state, List.drop_zero, List.take_zero, List.nil_append] using ends
          obtain ⟨_, _, _, actual, land, more⟩ := ih stack down cont
          refine ⟨_, _, _, ?_, land, SegmentRun.thenRun path more⟩
          simpa only [state, List.drop_zero, List.take_zero, List.nil_append] using actual

def Passage.loop {rs : List ValueType} {count : Nat}
    (a : Passage m im entry arity n body ps t stop (⟨ts,[]⟩ :: ls) ts.length off ts p)
    (safe : floor ≤ ts.length) (shape : Matches a.out (rs.reverse ++ ts)) (size : count = rs.length) :
    Passage m im entry arity n body ps t stop ls floor off ts [.loop 0 count p [] rs] :=
  ⟨a.last, some (rs.reverse ++ ts), a.need, fun pcs => a.check (off :: pcs),
    Flat.cons (Flat.loop a.packed) Flat.empty, by
    intro pcs ok shallow e pos lim children ws vs fit α fuel st host limit ends
    rw [exec] at ends ⊢
    have inner : execOne fuel m st (state ps ws vs) (.loop 0 count p [] rs) host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨us, dst, c, eval, result, path⟩ := a.loopRun safe shape size ok shallow children fit limit inner
    rw [eval]
    refine ⟨us, dst, c, ?_, result, path⟩
    cases c <;> simp [exec]⟩

#print axioms Passage.loopRun
#print axioms Passage.loop

end LeanExe.X86.Native.Typed
