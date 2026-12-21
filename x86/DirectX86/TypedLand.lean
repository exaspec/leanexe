module

public import DirectX86.TypedConditional

/-! A block label consumes its own break and propagates every outer transfer. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem Holds.prepend (xs : List Value) (safe : floor ≤ vs.length) :
    Holds floor vs (xs ++ vs) := by
  intro j small
  rw [List.length_append, show xs.length + vs.length - j = xs.length + (vs.length-j) by omega,
    ← List.drop_drop, List.drop_left]

def Matches (out : Option (List ValueType)) (expected : List ValueType) : Prop :=
  ∀ ds, out = some ds → ds = expected

theorem Landing.close {c : Continuation α} {out : Option (List ValueType)}
    {rs : List ValueType} {count : Nat}
    (h : Landing st ps t stop (⟨ts, rs.reverse⟩ :: ls) (last :: pcs) ts.length vs last out us pc c)
    (len : vs.length = ts.length) (safe : floor ≤ ts.length)
    (shape : Matches out (rs.reverse ++ ts)) (size : count = rs.length) :
    Landing st ps t stop ls pcs floor vs last (some (rs.reverse ++ ts)) us pc
      (Control.leave count vs c) := by
  cases h with
  | @done ds ys dest eq fit hold =>
    have same := shape ds eq
    subst ds
    have keep := hold ts.length (Nat.le_refl _)
    have total : ys.length = count+ts.length := by simp [fit.length, size]
    rw [len, total, Nat.sub_self, Nat.add_sub_cancel, List.drop_zero] at keep
    have take : ys.take count ++ vs = ys := by rw [keep, List.take_append_drop]
    change Landing _ _ _ _ _ _ _ _ _ _ _ _ (.Fallthrough st (state ps us (ys.take count ++ vs)))
    rw [take]
    exact .done dest rfl fit (fun j small => hold j (small.trans safe))
  | jump jump =>
    cases jump with
    | ret dest enc => exact .jump (.ret dest enc)
    | @br j l xs found dest fit =>
      cases j with
      | succ j => exact .jump (.br (j := j) (l := l) found dest fit)
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst l
        simp only [List.length_reverse, ← size, len, Nat.sub_self, List.drop_zero] at fit
        exact .done dest rfl fit (Holds.prepend _ (by omega))

theorem blockExec {rs : List ValueType} {count : Nat} :
    exec (fuel+1) m st (state ps ws vs) [.block 0 count p [] rs] host =
    Control.leave count vs (exec fuel m st (state ps ws vs) p host) := by
  rw [exec, execOne.eq_def]
  cases eq : exec fuel m st (state ps ws vs) p host with
  | Break j => cases j <;> simp [exec, Control.leave, carry, state] at eq ⊢ <;> simp [eq]
  | _ => simp [exec, Control.leave, carry, state] at eq ⊢; simp [eq]

def Passage.block {rs : List ValueType} {count : Nat}
    (a : Passage m im entry arity n body ps t stop (⟨ts,rs.reverse⟩ :: ls) ts.length off ts p)
    (safe : floor ≤ ts.length) (shape : Matches a.out (rs.reverse ++ ts)) (size : count = rs.length) :
    Passage m im entry arity n body ps t stop ls floor off ts [.block 0 count p [] rs] :=
  ⟨a.last, some (rs.reverse ++ ts), a.need, fun pcs => a.check (a.last :: pcs),
    Flat.cons (Flat.block a.packed) Flat.empty, by
    intro pcs ok shallow e pos lim children ws vs fit α fuel st host limit ends
    cases fuel with
    | zero => exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      rw [blockExec] at ends ⊢
      have inner : exec f m st (state ps ws vs) p host ≠ .OutOfFuel := by
        intro bad
        rw [bad] at ends
        exact ends rfl
      obtain ⟨us, dst, c, eval, result, path⟩ := a.run ok (shallow.push safe)
        children fit (Depth.down limit (Nat.le_succ _)) inner
      rw [eval]
      exact ⟨_, _, _, rfl, result.close fit.length safe shape size, path⟩⟩

#print axioms Landing.close
#print axioms Passage.block

end LeanExe.X86.Native.Typed
