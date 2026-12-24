module

public import Demos.ATC.IssuedAuthority

@[expose] public section

/-! A decision under uncertain evidence.  The adapter supplies a finite list of possible
evidence histories and a test of each against the raw evidence.  A new grant is endorsed
only when some branch fits and its strip is free in every fitting branch.  With no fitting
branch the answer is `inconsistent`, distinct from a refusal.  The guarantee for the actual
history needs a fitting branch with the actual events on the strip of the grant.  Only the
evidence of issued movements is uncertain here: the authority's book is the same in every
branch.  A request other than a new grant gets the authority's answer whatever the
branches, so uncertainty never blocks a release. -/

namespace Demos.ATC.Issued

inductive Verdict where
  | endorse | withhold | inconsistent
  deriving DecidableEq, Repr

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

def judge (c : Authority.Setup ι) (book : Authority.Book ι) (fits : List (Event κ) → Bool)
    (branches : List (List (Event κ))) (q : Authority.Request ι) : Verdict :=
  match q.change c with
  | .grant r _ =>
    if branches.any fits then
      if Authority.answer c book q = .ok && branches.all (fun h => !fits h || (run h).free r)
      then .endorse else .withhold
    else .inconsistent
  | _ => if Authority.answer c book q = .ok then .endorse else .withhold

/-- A new grant is endorsed exactly when some branch fits, the authority allows it, and no
fitting branch has an open duty on its strip. -/
theorem judge_grant_iff (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) (branches : List (List (Event κ)))
    {q : Authority.Request ι} {r : Runway} {u : Authority.Owner ι}
    (grant : q.change c = .grant r u) :
    judge c book fits branches q = .endorse ↔
      (∃ h ∈ branches, fits h = true) ∧ Authority.answer c book q = .ok ∧
        ∀ h ∈ branches, fits h = true → ¬ Occupied h r := by
  unfold judge
  rw [grant]
  have each : (branches.all fun h => !fits h || (run h).free r) = true ↔
      ∀ h ∈ branches, fits h = true → ¬ Occupied h r := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← free_run_iff]
    apply forall₂_congr
    intro h _
    cases fits h <;> simp
  by_cases some : branches.any fits = true
  · simp only [some, ↓reduceIte]
    have some' := List.any_eq_true.mp some
    by_cases ok : Authority.answer c book q = .ok
    · by_cases all : (branches.all fun h => !fits h || (run h).free r) = true
      · simpa [ok, all, some'] using each.mp all
      · simp only [ok, all, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          reduceCtorEq, false_iff, not_and]
        exact fun _ _ free => all (each.mpr free)
    · simp [ok]
  · simp only [some, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    exact fun ⟨h, mem, f⟩ => absurd (List.any_eq_true.mpr ⟨h, mem, f⟩) some

/-- The answer is `inconsistent` exactly for a new grant with no fitting branch. -/
theorem judge_inconsistent_iff (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) (branches : List (List (Event κ)))
    (q : Authority.Request ι) :
    judge c book fits branches q = .inconsistent ↔
      (∃ r u, q.change c = .grant r u) ∧ ∀ h ∈ branches, fits h = false := by
  unfold judge
  cases eq : q.change c with
  | grant r u =>
    by_cases some : branches.any fits = true
    · have := List.any_eq_true.mp some
      simp only [some, ↓reduceIte]
      constructor
      · intro yes
        split at yes <;> cases yes
      · rintro ⟨_, none⟩
        obtain ⟨h, mem, f⟩ := this
        exact absurd f (by simp [none h mem])
    · simp only [some, Bool.false_eq_true, ↓reduceIte, true_iff]
      refine ⟨⟨r, u, rfl⟩, fun h mem => ?_⟩
      cases f : fits h
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨h, mem, f⟩) some
  | keep => simp only [reduceCtorEq, exists_false, false_and, iff_false]; split <;> simp
  | release r u => simp only [reduceCtorEq, exists_false, false_and, iff_false]; split <;> simp

/-- A request other than a new grant gets the authority's answer, whatever the branches. -/
theorem judge_nongrant (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) (branches : List (List (Event κ)))
    {q : Authority.Request ι} (none : ∀ r u, q.change c ≠ .grant r u) :
    judge c book fits branches q = .endorse ↔ Authority.answer c book q = .ok := by
  unfold judge
  cases eq : q.change c with
  | grant r u => exact absurd eq (none r u)
  | _ => split <;> simp_all

/-- If some fitting branch has the actual history's events on the strip of a new grant, an
endorsement holds for the actual history.  A request other than a new grant needs no
branch. -/
theorem judge_sound (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) {branches : List (List (Event κ))}
    {q : Authority.Request ι} {actual : List (Event κ)}
    (cover : ∀ r u, q.change c = .grant r u → ∃ h ∈ branches, fits h = true ∧
      (h.filter fun e => e.visit.runway = r) = actual.filter fun e => e.visit.runway = r)
    (yes : judge c book fits branches q = .endorse) :
    Authority.answer c book q = .ok ∧ ¬ Blocks actual (q.change c) := by
  cases eq : q.change c with
  | grant r u =>
    obtain ⟨_, ok, free⟩ := (judge_grant_iff c book fits branches eq).mp yes
    obtain ⟨h, mem, fit, same⟩ := cover r u eq
    refine ⟨ok, fun o => free h mem fit ?_⟩
    have o : Occupied actual r := o
    rw [occupied_filter, same, ← occupied_filter]
    exact o
  | keep =>
    exact ⟨(judge_nongrant c book fits branches (by simp [eq])).mp yes, id⟩
  | release r u =>
    exact ⟨(judge_nongrant c book fits branches (by simp [eq])).mp yes, id⟩

/-- The same guarantee when the adapter lists the actual history itself. -/
theorem judge_sound_member (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) {branches : List (List (Event κ))}
    {q : Authority.Request ι} {actual : List (Event κ)}
    (cover : actual ∈ branches) (fit : fits actual = true)
    (yes : judge c book fits branches q = .endorse) :
    Authority.answer c book q = .ok ∧ ¬ Blocks actual (q.change c) :=
  judge_sound c book fits (fun _ _ _ => ⟨actual, cover, fit, rfl⟩) yes

/-- At the book of a joint stream, the authority's part is its policy on the forwarded
requests. -/
theorem judge_execute (c : Authority.Setup ι) (xs : List (Input ι κ))
    (fits : List (Event κ) → Bool) (branches : List (List (Event κ)))
    {q : Authority.Request ι} {r : Runway} {u : Authority.Owner ι}
    (grant : q.change c = .grant r u) :
    judge c (execute c xs).book fits branches q = .endorse ↔
      (∃ h ∈ branches, fits h = true) ∧
        Authority.Allows c (Authority.ledger c (forwarded c xs)) q ∧
        ∀ h ∈ branches, fits h = true → ¬ Occupied h r := by
  rw [judge_grant_iff c _ fits branches grant, execute_book, Authority.next_iff]

/-- An issue that may or may not have occurred before the events `post`, which say nothing
of its visit.  Without it, the grant is endorsed.  With it as a second fitting branch, the
strip is held and the grant is withheld. -/
theorem optional_issue (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) (pre post : List (Event κ)) {v : Visit κ}
    {q : Authority.Request ι} {u : Authority.Owner ι}
    (grant : q.change c = .grant v.runway u)
    (silent : ∀ e ∈ post, e.visit ≠ v)
    (allowed : Authority.answer c book q = .ok)
    (free : ¬ Occupied (pre ++ post) v.runway)
    (without : fits (pre ++ post) = true)
    (with_ : fits (pre ++ ⟨v, .issued⟩ :: post) = true) :
    judge c book fits [pre ++ post] q = .endorse ∧
      Occupied (pre ++ ⟨v, .issued⟩ :: post) v.runway ∧
      judge c book fits [pre ++ post, pre ++ ⟨v, .issued⟩ :: post] q = .withhold := by
  have held : Occupied (pre ++ ⟨v, .issued⟩ :: post) v.runway := by
    unfold Occupied
    refine ⟨v, rfl, ?_⟩
    have drop : (post.filter fun e => e.visit = v) = [] :=
      List.filter_eq_nil_iff.mpr fun e mem => by simp [silent e mem]
    have same : ((pre ++ [Event.mk v .issued]).filter fun e => e.visit = v) =
        (pre ++ Event.mk v .issued :: post).filter fun e => e.visit = v := by
      simp [List.filter_append, drop]
    exact (interleaving v same).mp (opening_opens pre (.inl rfl))
  refine ⟨?_, held, ?_⟩
  · apply (judge_grant_iff c book fits _ grant).mpr
    refine ⟨⟨_, List.mem_singleton_self _, without⟩, allowed, ?_⟩
    intro h mem _
    rw [List.mem_singleton] at mem
    subst mem
    exact free
  · have no : judge c book fits [pre ++ post, pre ++ ⟨v, .issued⟩ :: post] q ≠ .endorse := by
      intro yes
      exact ((judge_grant_iff c book fits _ grant).mp yes).2.2 _ (by simp) with_ held
    have fine : judge c book fits [pre ++ post, pre ++ ⟨v, .issued⟩ :: post] q ≠ .inconsistent := by
      intro yes
      have := ((judge_inconsistent_iff c book fits _ q).mp yes).2 (pre ++ post) (by simp)
      rw [without] at this
      cases this
    revert no fine
    cases judge c book fits [pre ++ post, pre ++ ⟨v, .issued⟩ :: post] q <;> simp

/-- The optional issue for a departure reservation on the visit's strip. -/
theorem optional_issue_reservation (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) (pre post : List (Event κ)) {v : Visit κ}
    (e : ι) {d : Departure} (strip : d.runway = v.runway)
    (silent : ∀ x ∈ post, x.visit ≠ v)
    (allowed : Authority.answer c book ⟨e, .propose (.reserveDeparture d)⟩ = .ok)
    (free : ¬ Occupied (pre ++ post) v.runway)
    (without : fits (pre ++ post) = true)
    (with_ : fits (pre ++ ⟨v, .issued⟩ :: post) = true) :
    judge c book fits [pre ++ post] ⟨e, .propose (.reserveDeparture d)⟩ = .endorse ∧
      judge c book fits [pre ++ post, pre ++ ⟨v, .issued⟩ :: post]
        ⟨e, .propose (.reserveDeparture d)⟩ = .withhold :=
  let r := optional_issue c book fits pre post (u := .departure e d.aircraft d.operation)
    (by simp [Authority.Request.change, strip]) silent allowed free without with_
  ⟨r.1, r.2.2⟩

/-- Branches that agree on the events of the strip's visits give the decision of that strip
history, however they differ elsewhere.  A gap elsewhere cannot add an issue on the strip. -/
theorem complete_strip (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event κ) → Bool) (branches : List (List (Event κ)))
    {q : Authority.Request ι} {r : Runway} {u : Authority.Owner ι}
    (grant : q.change c = .grant r u) (known : List (Event κ))
    (some : ∃ h ∈ branches, fits h = true)
    (agree : ∀ h ∈ branches, fits h = true →
      (h.filter fun e => e.visit.runway = r) = known.filter fun e => e.visit.runway = r) :
    judge c book fits branches q = .endorse ↔
      Authority.answer c book q = .ok ∧ ¬ Occupied known r := by
  rw [judge_grant_iff c book fits branches grant]
  obtain ⟨h₀, mem₀, fit₀⟩ := some
  have same : ∀ h ∈ branches, fits h = true → (Occupied h r ↔ Occupied known r) := by
    intro h mem fit
    rw [occupied_filter h, occupied_filter known, agree h mem fit]
  constructor
  · rintro ⟨_, ok, free⟩
    exact ⟨ok, fun o => free h₀ mem₀ fit₀ ((same h₀ mem₀ fit₀).mpr o)⟩
  · rintro ⟨ok, free⟩
    exact ⟨⟨h₀, mem₀, fit₀⟩, ok, fun h mem fit o => free ((same h mem fit).mp o)⟩

end Demos.ATC.Issued
