module

public import DirectX86.CompletedCall

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b : Source α} {h : Host α}
    {i n k : Nat} {st t : Store α} {args : List Value} {xs : List (Request α)}
    {out : ObservableOutcome} {ks : List StepKind}

theorem Prefix.at_peak (p : Prefix m im n a xs b) :
    ∃ kinds, Steps a.config kinds b.config ∧
      Prefix m im (peak m im a.frames kinds) a xs b := by
  induction p with
  | nil => exact ⟨[], .refl _, .nil (Nat.le_refl _)⟩
  | cons _ now _ ih =>
    cases now with
    | @step u v kind stack act =>
      obtain ⟨rest, steps, path⟩ := ih
      exact ⟨kind :: rest, .cons act steps,
        .cons (Nat.le_max_left ..) (.step act) (path.weaken (Nat.le_max_right ..))⟩

theorem Prefix.bounds_peak (p : Prefix m im n a xs b) (last : terminal b out)
    {c : Config α} (steps : Steps a.config ks c) :
    peak m im a.frames ks ≤ n := by
  induction p generalizing ks with
  | nil fits =>
    cases steps with
    | refl => exact fits
    | cons act _ => exact False.elim (last.noMove (m := m) (im := im) (.step act))
  | cons fits now _ ih =>
    cases now with
    | step act =>
      cases steps with
      | refl => exact fits
      | cons first rest =>
        obtain ⟨rfl, rfl⟩ := step_deterministic act first
        exact Nat.max_le.mpr ⟨fits, ih last rest⟩

def Peak (m : Module) (im : Native.Image) (h : Host α) (i : Nat)
    (st : Store α) (args : List Value) (n : Nat) (xs : List (Request α))
    (t : Store α) (out : ObservableOutcome) : Prop :=
  ∃ a b ks, beginCall m im h.env i st args a ∧ Steps a.config ks b.config ∧
    peak m im a.frames ks = n ∧ Prefix m im n a xs b ∧
    terminal b out ∧ b.config.store.wasm = t

theorem Peak.completes (p : Peak m im h i st args n xs t out) :
    Completes m im h i st args n xs t out := by
  obtain ⟨a,b,_,entry,_,_,done⟩ := p
  exact ⟨a,b,entry,done⟩

theorem Peak.least (p : Peak m im h i st args n xs t out)
    {ys u other} (done : Completes m im h i st args k ys u other) : n ≤ k := by
  obtain ⟨_,_,_,entry,steps,rfl,_⟩ := p
  obtain ⟨_,_,first,path,last,_⟩ := done
  cases entry.unique first
  exact path.bounds_peak last steps

theorem Completes.peak (done : Completes m im h i st args k xs t out) :
    ∃ n ≤ k, Peak m im h i st args n xs t out := by
  obtain ⟨a,b,entry,path,last,rfl⟩ := done
  obtain ⟨ks,steps,exactPath⟩ := path.at_peak
  exact ⟨_,path.bounds_peak last steps,a,b,ks,entry,steps,rfl,exactPath,last,rfl⟩

#print axioms Peak.least
#print axioms Completes.peak

end LeanExe.X86.Execution
