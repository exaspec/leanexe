module

public import DirectX86.Defined
public import DirectX86.ScalarProfile

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm

variable {vs ws : List Value} {ts us : List ValueType} {v : Value} {t : ValueType} {i : Nat}

theorem typed.append (a : typed vs ts) (b : typed ws us) : typed (vs ++ ws) (ts ++ us) := by
  induction vs generalizing ts with
  | nil => cases ts with
    | nil => exact b
    | cons => contradiction
  | cons hd tl ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨one,rest⟩ := show hasType hd x ∧ typed tl xs from a
      exact show hasType hd x ∧ typed (tl ++ ws) (xs ++ us) from ⟨one,ih rest⟩

theorem typed.rev (a : typed vs ts) : typed vs.reverse ts.reverse := by
  induction vs generalizing ts with
  | nil => cases ts <;> first | contradiction | trivial
  | cons hd tl ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨one,rest⟩ := show hasType hd x ∧ typed tl xs from a
      rw [List.reverse_cons,List.reverse_cons]
      exact (ih rest).append (show typed [hd] [x] from ⟨one,trivial⟩)

theorem typed.split (a : typed vs (ts ++ us)) :
    ∃ xs ys, vs = xs ++ ys ∧ typed xs ts ∧ typed ys us := by
  induction ts generalizing vs with
  | nil => exact ⟨[],vs,rfl,trivial,a⟩
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons hd tl =>
      obtain ⟨one,rest⟩ := show hasType hd x ∧ typed tl (xs ++ us) from a
      obtain ⟨ys,zs,rfl,ty,tz⟩ := ih rest
      exact ⟨hd::ys,zs,rfl,show hasType hd x ∧ typed ys xs from ⟨one,ty⟩,tz⟩

theorem typed.read (a : typed vs ts) (found : ts[i]? = some t) :
    ∃ x, vs[i]? = some x ∧ hasType x t := by
  induction vs generalizing ts i with
  | nil => cases ts <;> first | contradiction | simp at found
  | cons hd tl ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨one,rest⟩ := show hasType hd x ∧ typed tl xs from a
      cases i with
      | zero => cases found; exact ⟨hd,rfl,one⟩
      | succ i => exact ih rest found

theorem typed.set (a : typed vs ts) (found : ts[i]? = some t) (ok : hasType v t) :
    typed (vs.set i v) ts := by
  induction vs generalizing ts i with
  | nil => cases ts <;> first | contradiction | simp at found
  | cons hd tl ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨one,rest⟩ := show hasType hd x ∧ typed tl xs from a
      cases i with
      | zero => cases found; exact show hasType v t ∧ typed tl xs from ⟨ok,rest⟩
      | succ i =>
        exact show hasType hd x ∧ typed (tl.set i v) xs from ⟨one,ih rest found⟩

theorem typed.zero (a : Native.NumericTypes ts) :
    typed (ts.map ValueType.zero) ts := by
  induction ts with
  | nil => trivial
  | cons x xs ih =>
    refine show hasType x.zero x ∧ typed (xs.map ValueType.zero) xs from
      ⟨?_,ih (fun _ mem => a _ (.tail _ mem))⟩
    rcases a x (.head _) with rfl | rfl | rfl | rfl <;> trivial

#print axioms typed.rev
#print axioms typed.split
#print axioms typed.set
#print axioms typed.zero

end LeanExe.X86.Execution
