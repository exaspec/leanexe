module

public import DirectX86.CallPieces

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Slot Typed Execution Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {ws : Words} {ty : ValueType} {ts : Stack} {val : Value} {vs : List Value}

theorem Seen.cleanOneAt (h : Seen v (cleanOne i ty) a () b)
    (room : v.slots ≤ n) (ok : hasType val ty) (rep : Dispatch.Represents (ws i).toBitVec val) :
    ∃ k, Travel v.image n a.code.size b.code.size ws (put ws i (bits val)) k := by
  unfold cleanOne at h
  split at h
  · obtain ⟨_,_,load,rest⟩ := h.split (loadA_t _) (by preserve; apply narrow_t)
    obtain ⟨_,_,mid,save⟩ := rest.split (narrow_t _) (fun _ => saveA_t _)
    exact ⟨_,load.clean mid save room ok rep⟩
  next wide =>
    obtain ⟨_,rfl⟩ := h.pure
    have word := clean_value ok rep
    rw [cleanWord,ite_eq_right wide] at word
    have same : put ws i (bits val) = ws := by
      funext j
      by_cases eq : j = i
      · subst j
        simp [put, UInt64.toBitVec_inj.mp word]
      · simp [put,eq]
    rw [same]
    exact ⟨0,Travel.same⟩

theorem Seen.results (h : Seen v (cleanResults first ts) a () b)
    (room : v.slots ≤ n) (ok : typed vs ts) (raw : AtWords ws first vs) :
    ∃ us k, Travel v.image n a.code.size b.code.size ws us k ∧
      (∀ j, j < first → us j = ws j) ∧ ExactWords us first vs := by
  induction ts generalizing vs a ws first with
  | nil =>
    cases vs with
    | nil =>
      obtain ⟨_,rfl⟩ := h.pure
      exact ⟨ws,0,Travel.same,fun _ _ => rfl,fun _ _ read => by simp at read⟩
    | cons => contradiction
  | cons ty ts ih =>
    cases vs with
    | nil => contradiction
    | cons x vs =>
      obtain ⟨tx,rest⟩ := show hasType x ty ∧ typed vs ts from ok
      rw [cleanResults] at h
      obtain ⟨_,_,one,tail⟩ := h.split (cleanOne_t _ _) (fun _ => cleanResults_t _ _)
      obtain ⟨_,head⟩ := one.cleanOneAt room tx (raw 0 x rfl)
      have later : AtWords (put ws first (bits x)) (first+1) vs := by
        intro j val hit
        rw [put,ite_eq_right (by omega), show first+1+j = first+(j+1) by omega]
        exact raw (j+1) _ hit
      obtain ⟨us,k,run,same,values⟩ := ih tail rest later
      refine ⟨us,_,head.thenDo run,?_,?_⟩
      · intro j lt
        rw [same _ (by omega),put,ite_eq_right (by omega)]
      · rintro (_|j) val hit
        · cases hit
          rw [Nat.add_zero,same _ (by omega)]
          simp [put]
        · rw [show first+j.succ = first+1+j by omega]
          exact values _ val hit

#print axioms Seen.results

end LeanExe.X86.Native.Interval
