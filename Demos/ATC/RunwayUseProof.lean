module

public import Demos.ATC.RunwayUse

@[expose] public section

/-! Every export against its reply relation of `Demos/ATC/RunwayUseSpec.lean`, on all words. -/

namespace Demos.ATC.RunwayUse

/-! ## Words -/

theorem flag_iff {w : UInt64} : flag w = true ↔ IsFlag w := by simp [flag, IsFlag]

theorem combinationOf_word (x : Combination) : combinationOf (combinationWord x) = x := by
  cases x <;> rfl
theorem itemOf_word (x : Item) : itemOf (itemWord x) = x := by cases x <;> rfl
theorem changeOf_word (x : Change) : changeOf (changeWord x) = x := by cases x <;> rfl
theorem entryOf_word (x : Entry) : entryOf (entryWord x) = x := by cases x <;> rfl
theorem frequencyOf_word (x : Frequency) : frequencyOf (frequencyWord x) = x := by
  cases x <;> rfl
theorem aidOf_word (x : Aid) : aidOf (aidWord x) = x := by cases x <;> rfl

theorem combinationOk_iff {w : UInt64} : combinationOk w = true ↔ IsCombination w := by
  unfold combinationOk IsCombination; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, combinationOf_word]⟩
theorem itemOk_iff {w : UInt64} : itemOk w = true ↔ IsItem w := by
  unfold itemOk IsItem; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, itemOf_word]⟩
theorem changeOk_iff {w : UInt64} : changeOk w = true ↔ IsChange w := by
  unfold changeOk IsChange; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, changeOf_word]⟩
theorem entryOk_iff {w : UInt64} : entryOk w = true ↔ IsEntry w := by
  unfold entryOk IsEntry; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, entryOf_word]⟩
theorem frequencyOk_iff {w : UInt64} : frequencyOk w = true ↔ IsFrequency w := by
  unfold frequencyOk IsFrequency; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, frequencyOf_word]⟩
theorem aidOk_iff {w : UInt64} : aidOk w = true ↔ IsAid w := by
  unfold aidOk IsAid; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, aidOf_word]⟩

theorem combinationWord_inj {x y : Combination} :
    combinationWord x = combinationWord y ↔ x = y := by cases x <;> cases y <;> decide
theorem changeWord_inj {x y : Change} : changeWord x = changeWord y ↔ x = y := by
  cases x <;> cases y <;> decide
theorem entryWord_inj {x y : Entry} : entryWord x = entryWord y ↔ x = y := by
  cases x <;> cases y <;> decide
theorem frequencyWord_inj {x y : Frequency} : frequencyWord x = frequencyWord y ↔ x = y := by
  cases x <;> cases y <;> decide

/-! ## The decisions on decoded values -/

theorem permitted_iff (c : Combination) (e d : Bool) :
    permitted c e d = true ↔ LocalPermitted c (e = true) (d = true) := by
  cases c <;> simp [permitted, LocalPermitted]

theorem entered_iff (c : Change) (e : Entry) : entered c e = true ↔ DailyEntry c e := by
  cases c <;> cases e <;> decide

theorem onFrequency_iff (f : Frequency) (c s : Bool) :
    onFrequency f c s = true ↔ f = .localControl ∨ (f = .groundControl ∧ c = true ∧ s = true) := by
  cases f <;> simp [onFrequency]

/-! ## The reply shape -/

/-- A reply `if v then grade p else 0` is exact for `valid` and `holds` when `v` decides `valid`
and, on valid words, `p` decides `holds`. -/
theorem exact_of {valid holds : Prop} {v p : Bool} (hv : v = true ↔ valid)
    (hp : valid → (p = true ↔ holds)) : Exact valid holds (if v then grade p else 0) := by
  by_cases k : valid
  · rw [ite_eq_left (hv.mpr k)]
    have e := hp k
    cases p
    · have n : ¬ holds := fun x => absurd (e.mpr x) (by simp)
      exact ⟨by simp [grade, n], by simp [grade, k, n], by simp [grade, k]⟩
    · have y : holds := e.mp rfl
      exact ⟨by simp [grade, k, y], by simp [grade, y], by simp [grade, k]⟩
  · have n : v = false := by
      cases c : v
      · rfl
      · exact absurd (hv.mp c) k
    rw [n]
    exact ⟨by simp [k], by simp [k], by simp [k]⟩

/-! ## The exports -/

theorem combination_exact (k e d : UInt64) : CombinationReply k e d (combination k e d) := by
  unfold CombinationReply combination
  refine exact_of (by simp only [Bool.and_eq_true, combinationOk_iff, flag_iff, and_assoc]) ?_
  rintro ⟨⟨c, rfl⟩, _, _⟩
  rw [combinationOf_word, permitted_iff]
  simp only [yes, beq_iff_eq]
  constructor
  · exact fun h => ⟨c, rfl, h⟩
  · rintro ⟨c', h, p⟩; rwa [combinationWord_inj.mp h] at p

theorem supervision_exact (s c : UInt64) : SupervisionReply s c (supervision s c) := by
  unfold SupervisionReply supervision
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff])
    (fun _ => by simp [yes, StandAlone])

theorem simultaneous_exact (n t a m : UInt64) :
    SimultaneousReply n t a m (simultaneous n t a m) := by
  unfold SimultaneousReply simultaneous
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, Assisted, UInt64.le_iff_toNat_le] <;> grind)

theorem basis_exact (n v p a s : UInt64) : BasisReply n v p a s (basis n v p a s) := by
  unfold BasisReply basis
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, Basis, and_assoc])

theorem landing_exact (p a c v : UInt64) : LandingReply p a c v (landing p a c v) := by
  unfold LandingReply landing
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff])
    (fun _ => by simp [yes, LandingConditions, UInt64.le_iff_toNat_le] <;> grind)

theorem directiveItem_exact (x a i : UInt64) : ItemReply x a i (directiveItem x a i) := by
  unfold ItemReply directiveItem
  exact exact_of (by simp only [Bool.and_eq_true, itemOk_iff, flag_iff, and_assoc])
    (fun _ => by simp [yes, ItemCovered] <;> grind)

theorem osReview_exact (v a d : UInt64) : ReviewReply v a d (osReview v a d) := by
  unfold ReviewReply osReview
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, SupervisorReview, and_assoc])

theorem nightIntersection_exact (i n o a : UInt64) :
    NightReply i n o a (nightIntersection i n o a) := by
  unfold NightReply nightIntersection
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, NightIntersection] <;> grind)

theorem dailyEntry_exact (c e : UInt64) : EntryReply c e (dailyEntry c e) := by
  unfold EntryReply dailyEntry
  refine exact_of (by simp only [Bool.and_eq_true, changeOk_iff, entryOk_iff]) ?_
  rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  rw [changeOf_word, entryOf_word, entered_iff]
  constructor
  · exact fun h => ⟨x, y, rfl, rfl, h⟩
  · rintro ⟨x', y', hx, hy, p⟩
    rwa [changeWord_inj.mp hx, entryWord_inj.mp hy] at p

theorem submission_exact (s p d i : UInt64) : SubmissionReply s p d i (submission s p d i) := by
  unfold SubmissionReply submission
  refine exact_of (by simp only [Bool.and_eq_true, flag_iff]) (fun _ => ?_)
  unfold Submitted
  by_cases h : d ≤ i
  · have hn := UInt64.le_iff_toNat_le.mp h
    simp [yes, h, hn, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h, and_assoc]
  · have hn : ¬ d.toNat ≤ i.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    simp [h, hn]

theorem changeNotice_exact (p n : UInt64) : ChangeReply p n (changeNotice p n) := by
  unfold ChangeReply changeNotice
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff])
    (fun _ => by simp [yes, ChangesNotified] <;> grind)

theorem approval_exact (n d p a t : UInt64) : ApprovalReply n d p a t (approval n d p a t) := by
  unfold ApprovalReply approval
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, ApprovalRetained, and_assoc])

theorem annualReview_exact (d v f a : UInt64) : AnnualReply d v f a (annualReview d v f a) := by
  unfold AnnualReply annualReview
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, AnnualReview] <;> grind)

theorem runwayDirective_exact (e c l g : UInt64) :
    DirectiveReply e c l g (runwayDirective e c l g) := by
  unfold DirectiveReply runwayDirective
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, RunwayDirective, and_assoc])

theorem authorization_exact (x d f c s : UInt64) :
    AuthorizationReply x d f c s (authorization x d f c s) := by
  unfold AuthorizationReply authorization
  refine exact_of (by simp only [Bool.and_eq_true, flag_iff, frequencyOk_iff, and_assoc]) ?_
  rintro ⟨_, _, ⟨q, rfl⟩, _, _⟩
  rw [frequencyOf_word]
  constructor
  · intro h
    refine ⟨q, rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, onFrequency_iff, yes, beq_iff_eq] at h
    exact h
  · rintro ⟨q', hq, h⟩
    rw [frequencyWord_inj.mp hq] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, onFrequency_iff, yes, beq_iff_eq]
    exact h

theorem memoryAid_exact (k p t d s w : UInt64) :
    AidReply k p t d s w (memoryAid k p t d s w) := by
  unfold AidReply memoryAid
  exact exact_of (by simp only [Bool.and_eq_true, aidOk_iff, flag_iff, and_assoc])
    (fun _ => by simp [yes, AidUse, and_assoc])

theorem exception_exact (a q c n d v : UInt64) :
    ExceptionReply a q c n d v (exception a q c n d v) := by
  unfold ExceptionReply exception
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, ExceptionApproved, and_assoc])

theorem coordinator_exact (t f c k d a o : UInt64) :
    CoordinatorReply t f c k d a o (coordinator t f c k d a o) := by
  unfold CoordinatorReply coordinator
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, CoordinatorAuthority, and_assoc] <;> grind)

theorem performance_exact (t n p : UInt64) : PerformanceReply t n p (performance t n p) := by
  unfold PerformanceReply performance
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, CoordinatorPerformance] <;> grind)

theorem diagrams_exact (i d g c : UInt64) : DiagramReply i d g c (diagrams i d g c) := by
  unfold DiagramReply diagrams
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff, and_assoc])
    (fun _ => by simp [yes, DiagramReview] <;> grind)

theorem exitDirective_exact (b d : UInt64) : ExitReply b d (exitDirective b d) := by
  unfold ExitReply exitDirective
  exact exact_of (by simp only [Bool.and_eq_true, flag_iff])
    (fun _ => by simp [yes, ExitDirective] <;> grind)

end Demos.ATC.RunwayUse
