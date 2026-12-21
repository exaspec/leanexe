module

public import DirectX86.Defined

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type}

def Path (a b : Config α) (n : Nat := 0) : Prop :=
  ∃ ks, Steps a ks b ∧ n ≤ ks.length

def Advances (a : Config α) (n : Nat) : Prop := ∃ b, Path a b n

variable {a b c : Config α} {kind : StepKind} {n k d : Nat}

theorem Path.refl : Path a a := ⟨[],.refl _,Nat.le_refl _⟩

theorem Path.single (h : Step a kind b) : Path a b 1 := ⟨_, .single h, Nat.le_refl _⟩

theorem Path.lower (p : Path a b n) (le : k ≤ n) : Path a b k := by
  obtain ⟨ks,h,l⟩ := p
  exact ⟨ks,h,Nat.le_trans le l⟩

theorem Path.trans (p : Path a b n) (q : Path b c k) (le : d ≤ n + k := by omega) :
    Path a c d := by
  obtain ⟨xs,h,l⟩ := p
  obtain ⟨ys,g,r⟩ := q
  exact ⟨xs ++ ys,h.trans g,by rw [List.length_append]; omega⟩

theorem Path.next (p : Path a c (n+1)) (step : Step a kind b) : Path b c n := by
  obtain ⟨ks,path,le⟩ := p
  cases path with
  | refl => simp at le
  | cons first rest =>
    obtain ⟨rfl,rfl⟩ := step_deterministic step first
    exact ⟨_,rest,Nat.le_of_succ_le_succ le⟩

theorem Advances.zero : Advances a 0 := ⟨_,Path.refl⟩

theorem Advances.prepend (p : Path a b n) (q : Advances b k) (le : d ≤ n+k := by omega) :
    Advances a d := by
  obtain ⟨c,path⟩ := q
  exact ⟨c,p.trans path le⟩

theorem Advances.next (q : Advances a (n+1)) (step : Step a kind b) : Advances b n := by
  obtain ⟨c,path⟩ := q
  exact ⟨c,path.next step⟩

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
