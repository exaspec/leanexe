module

public import Demos.ATC.TaxiIssue

@[expose] public section

namespace Demos.ATC.Taxi

/-- Every completed crossing has an earlier clearance naming the route's point at that visit.
A clearance for a future crossing may already appear in the log. -/
def Covered (site : Site) (done : List Nat) (log : List Clearance) (points : List Point) : Prop :=
  Clears site done 0 log points ∧
    ∀ (i d : Nat), done[i]? = some d → ∃ (p : Point) (t : Nat),
      points[i]? = some p ∧ (log.flatMap Clearance.points)[i]? = some p ∧
        (issueTimes log)[i]? = some t ∧ t < d

theorem issueTimes_length (log : List Clearance) :
    (issueTimes log).length = (log.flatMap Clearance.points).length := by
  induction log with
  | nil => rfl
  | cons cl rest ih =>
    unfold issueTimes at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih]

theorem covered_iff (aircraft current : UInt64) (site : Site) (done : List Nat)
    (log : List Clearance) (points : List Point) (fits : Within site done 0 log points) :
    Covered site done log points ↔
      (∀ x ∈ issueCalls aircraft current site done 0 log points, issue x = 0) ∧
        done.length ≤ (log.flatMap Clearance.points).length := by
  rw [issueCalls_iff aircraft current site done 0 log points fits]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    apply Nat.le_of_not_gt
    intro hs
    obtain ⟨_, _, _, hn, _⟩ := h _ _ (List.getElem?_eq_getElem hs)
    simp at hn
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro i d hd
    have hi := List.getElem?_eq_some_iff.mp hd
    have hn := Nat.lt_of_lt_of_le hi.choose h
    have ht := List.getElem?_eq_getElem (show i < (issueTimes log).length from
      by rw [issueTimes_length]; exact hn)
    have hp := List.getElem?_eq_getElem hn
    refine ⟨_, _, ?_, hp, ht, clears_issued_before hc i _ _ ht (by simpa using hd)⟩
    have he := congrArg (fun ps : List Point => ps[i]?) (clears_prefix hc)
    simpa only [List.getElem?_take, hn, ite_true] using he.trans hp

end Demos.ATC.Taxi
