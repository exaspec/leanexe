module

public import DirectX86.CallBalance

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type}

def Path (a b : Config α) (n : Nat := 0) (tag : Change := .same) : Prop :=
  ∃ ks, Steps a ks b ∧ n ≤ ks.length ∧ Order a b tag ks

def Advances (a : Config α) (n : Nat) : Prop := ∃ b, Path a b n .any

variable {a b c : Config α} {kind : StepKind} {n k d : Nat} {tag : Change}

theorem Path.refl : Path a a :=
  ⟨[],.refl _,Nat.le_refl _,fun _ ok => ⟨ok,fun _ => .nil⟩⟩

theorem Path.single (h : Step a kind b) (same : a.store.runtime = b.store.runtime := by rfl)
    (sig : change kind = tag ∨ tag = .any := by first | exact .inl rfl | exact .inr rfl)
    (ok : Closed a → internal kind = true := by intro; rfl) : Path a b 1 tag :=
  ⟨_,.single h,Nat.le_refl _,.single same sig ok⟩

theorem Path.lower (p : Path a b n tag) (le : k ≤ n) : Path a b k tag := by
  obtain ⟨ks,h,l,ok⟩ := p
  exact ⟨ks,h,Nat.le_trans le l,ok⟩

theorem Path.trans (p : Path a b n) (q : Path b c k tag) (le : d ≤ n + k := by omega) :
    Path a c d tag := by
  obtain ⟨xs,h,l,first⟩ := p
  obtain ⟨ys,g,r,last⟩ := q
  refine ⟨xs ++ ys,h.trans g,by rw [List.length_append]; omega,?_⟩
  intro check absent
  obtain ⟨middle,head⟩ := first (by decide) absent
  obtain ⟨endAt,tail⟩ := last check middle
  exact ⟨endAt,fun d => (head d).trans (tail d)⟩

theorem Path.call (p : Path a b n .push) (q : Path b c k .pop) (le : d ≤ n + k := by omega) :
    Path a c d := by
  obtain ⟨xs,h,l,first⟩ := p
  obtain ⟨ys,g,r,last⟩ := q
  refine ⟨xs ++ ys,h.trans g,by rw [List.length_append]; omega,?_⟩
  intro _ absent
  obtain ⟨middle,head⟩ := first (by decide) absent
  obtain ⟨endAt,tail⟩ := last (by decide) middle
  exact ⟨endAt,fun d => (head d).trans (tail (d+1))⟩

theorem Path.next (p : Path a c (n+1) tag) (step : Step a kind b)
    (same : a.store.runtime = b.store.runtime) (flat : change kind = .same) :
    Path b c n tag := by
  obtain ⟨ks,path,le,order⟩ := p
  cases path with
  | refl => simp at le
  | cons first rest =>
    obtain ⟨rfl,rfl⟩ := step_deterministic step first
    refine ⟨_,rest,Nat.le_of_succ_le_succ le,?_⟩
    intro check absent
    obtain ⟨last,ok⟩ := order check (by rwa [Closed,same])
    exact ⟨last,fun d => (ok d).tail flat⟩

theorem Path.forget (p : Path a b n tag) : Path a b n .any := by
  obtain ⟨ks,h,l,_⟩ := p
  exact ⟨ks,h,l,fun ne => False.elim (ne rfl)⟩

theorem Path.appendAny {tag' : Change} (p : Path a b n tag) (q : Path b c k tag')
    (le : d ≤ n + k := by omega) : Path a c d .any := by
  obtain ⟨xs,h,l,_⟩ := p
  obtain ⟨ys,g,r,_⟩ := q
  exact ⟨xs ++ ys,h.trans g,by rw [List.length_append]; omega,fun ne => False.elim (ne rfl)⟩

theorem Advances.zero : Advances a 0 := ⟨_,Path.refl.forget⟩

theorem Advances.prepend (p : Path a b n tag) (q : Advances b k) (le : d ≤ n+k := by omega) :
    Advances a d := by
  obtain ⟨c,path⟩ := q
  exact ⟨c,p.appendAny path le⟩

theorem Advances.next (q : Advances a (n+1)) (step : Step a kind b) : Advances b n := by
  obtain ⟨c,ks,path,le,_⟩ := q
  cases path with
  | refl => simp at le
  | cons first rest =>
    obtain ⟨rfl,rfl⟩ := step_deterministic step first
    exact ⟨c,_,rest,Nat.le_of_succ_le_succ le,fun ne => False.elim (ne rfl)⟩

theorem Advances.safe {ks} (path : Steps a ks b) (prog : Advances a (ks.length+1)) :
    ∃ r, stepChecked? b = .ok r := by
  induction path with
  | refl =>
    obtain ⟨c,xs,p,le⟩ := prog
    cases p with
    | refl => simp at le
    | cons head => exact ⟨_,stepChecked?_complete head⟩
  | cons first _ ih => exact ih (prog.next first)

theorem toPrefix (m : Module) (im : Native.Image) (stack : List Activation)
    {ks} (p : Steps a ks b) :
    ∃ n xs final, Prefix m im n ⟨a,stack⟩ xs ⟨b,final⟩ := by
  induction p generalizing stack with
  | refl => exact ⟨_,_,_,.nil (Nat.le_refl _)⟩
  | @cons a kind b _ _ first rest ih =>
    obtain ⟨n,xs,z,path⟩ := ih (live m im stack kind)
    exact ⟨_,_,_,.cons (Nat.le_max_left _ n) (.step first)
      (path.weaken (Nat.le_max_right _ _))⟩

#print axioms Advances.safe
#print axioms toPrefix

end LeanExe.X86.Execution.Fuel
