module

public import X86User.Proofs.Fair
public import X86Demo.Output

@[expose] public section

open X86 X86.User
namespace LeanExe.X86.RunTrace

variable {I : Interface} {κ ω : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
    {W : World I ω} {s t : Closed I κ ω}

theorem after_step {a b : UserMachine I κ} {l}
    (move : Step isa h K a l b) (done : a.status.isSome) : b.status.isSome := by
  cases move with
  | kernel _ work =>
    cases work with
    | endAll => rfl
    | answer ans => cases ans <;> exact done
    | _ => exact done
  | _ => exact done

theorem ended {r : Run isa h K W s} {i j : Nat} (done : (r.state i).status.isSome)
    (le : i ≤ j) : (r.state j).status.isSome := by
  induction le with
  | refl => exact done
  | step le ih =>
    have moves {a b : Closed I κ ω} {l} (move : Closed.Step isa h K W a l b)
        (last : a.status.isSome) : b.status.isSome := by
      cases move with
      | ofMachine step | sync step => exact after_step step last
      | ofWorld => exact last
    exact moves (r.step _) ih

theorem trace {r : Run isa h K W s} {i j : Nat} (le : i ≤ j) :
    (r.state i).trace <+: (r.state j).trace := by
  induction le with
  | refl => exact List.prefix_rfl
  | step le ih =>
    have moves {a b : Closed I κ ω} {l} (move : Closed.Step isa h K W a l b) :
        a.trace <+: b.trace := by
      cases move with
      | sync => exact ⟨_, rfl⟩
      | _ => exact List.prefix_rfl
    exact ih.trans (moves (r.step _))

theorem reached (r : Run isa h K W s) (n : Nat) : Reachable isa h K W s (r.state n) := by
  induction n with
  | zero => rw [r.first]; exact .start
  | succ k ih => exact .step ih (r.step k)

theorem complete {post : ω → List (Event I) → I.Status → Prop}
    (done : Total isa h K W s post) (atState : Reachable isa h K W s t) :
    ∃ r : Run isa h K W s, r.Fair ∧ ∃ k n rc, r.state k = t ∧ k ≤ n ∧
      t.trace <+: (r.state n).trace ∧ (r.state n).status = some rc ∧
      post (r.state n).world (r.state n).trace rc := by
  obtain ⟨r,fair,k,rfl⟩ := fairRunExists _ _ _ _ _ _ _ _ _ done.1.1 atState
  obtain ⟨n,finished⟩ := done.2 r fair
  obtain ⟨rc,last⟩ := Option.isSome_iff_exists.mp (ended (r := r) finished (Nat.le_add_left n k))
  have le := Nat.le_add_right k n
  exact ⟨r,fair,k,k+n,rc,rfl,le,trace le,last,done.1.2 _ _ (reached r _) last⟩

theorem output {fd : U64} {a b : List (Event Linux.interface)}
    (le : a <+: b) : Linux.output fd a <+: Linux.output fd b := by
  obtain ⟨xs,rfl⟩ := le
  rw [Linux.output, Linux.output, List.flatMap_append]
  exact ⟨_, rfl⟩

#print axioms complete
#print axioms output

end LeanExe.X86.RunTrace
