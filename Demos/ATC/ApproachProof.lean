module

public import Demos.ATC.Approach
public import Demos.ATC.DepartProof

@[expose] public section

/-! The flags of an arrival agree with the specification after every chronological history, the
findings of every act agree with `Meets`, the evidence holds exactly the failed tests of the
observed records, and the status agrees with the predicates of authority, occupancy, incursion,
duties, release, and evidence.  The flags and replies of a visit depend only on that visit's
records.  The remaining theorems state the selected FAA criteria and the project's rules over
the specification. -/

namespace Demos.ATC.Approach

open Demos.ATC.Depart (Since since_concat split_concat since_absent since_extend)

theorem after_concat {α : Type} {h : List α} {e : α} {start : List α → α → Prop}
    {stop : α → Prop} :
    After (h ++ [e]) start stop ↔ start h e ∨ (After h start stop ∧ ¬ stop e) :=
  split_concat

theorem after_extend {α : Type} {h t : List α} {start : List α → α → Prop} {stop : α → Prop}
    (s : After h start stop) (none : ∀ y ∈ t, ¬ stop y) : After (h ++ t) start stop := by
  obtain ⟨b, x, r, rfl, sx, no⟩ := s
  refine ⟨b, x, r ++ t, by simp, sx, ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with m | m
  · exact no y m
  · exact none y m

/-- One more element of a history: `Between` holds when the element starts it on the elements
before it, or when it held before and the element does not stop it on those elements. -/
theorem between_concat {α : Type} {h : List α} {e : α} {start stop : List α → α → Prop} :
    Between (h ++ [e]) start stop ↔ start h e ∨ (Between h start stop ∧ ¬ stop h e) := by
  constructor
  · rintro ⟨b, x, r, eq, sx, none⟩
    obtain rfl | ⟨r', y, rfl⟩ : r = [] ∨ ∃ r' y, r = r' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat r
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl sx
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      refine .inr ⟨⟨b, x, r', rfl, sx, fun k lt => ?_⟩, ?_⟩
      · have := none k (by simp; omega)
        rwa [List.take_append_of_le_length (by omega), List.getElem_append_left lt] at this
      · have := none r'.length (by simp)
        simpa using this
  · rintro (se | ⟨⟨b, x, r, rfl, sx, none⟩, ne⟩)
    · exact ⟨h, e, [], rfl, se, fun k lt => absurd lt (by simp)⟩
    · refine ⟨b, x, r ++ [e], by simp, sx, fun k lt => ?_⟩
      by_cases hk : k < r.length
      · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hk]
        exact none k hk
      · have : k = r.length := by simp at lt; omega
        subst this
        simpa using ne

theorem exists_concat {h : List Record} {r : Record} {P : Record → Prop} :
    (∃ x ∈ h ++ [r], P x) ↔ (∃ x ∈ h, P x) ∨ P r := by
  simp [or_and_right, exists_or]

theorem exists_extend {h t : List Record} {P : Record → Prop} (e : ∃ x ∈ h, P x) :
    ∃ x ∈ h ++ t, P x := by
  obtain ⟨x, m, p⟩ := e
  exact ⟨x, List.mem_append_left _ m, p⟩

section concat

variable {h : List Record} {v : Visit} {r : Record}

theorem cleared_concat :
    Cleared (h ++ [r]) v ↔ (SeenIf v [.clear] (·.says.runway) r ∧ ¬ Spent h v) ∨
      (Cleared h v ∧
        ¬ (Seen v [.withhold, .goAround, .intent, .change, .exit, .left, .wrongSurface] r ∨
          SeenIf v [.clear] (!·.says.runway) r)) :=
  after_concat

theorem goAround_concat : GoAround (h ++ [r]) v ↔ GoAround h v ∨ Seen v [.goAround, .intent] r :=
  exists_concat

theorem spent_concat :
    Spent (h ++ [r]) v ↔
      Spent h v ∨ Seen v [.goAround, .intent, .change, .touchdown, .wrongSurface, .exit, .left] r :=
  exists_concat

theorem crossed_concat : Crossed (h ++ [r]) v ↔ Crossed h v ∨ Seen v [.threshold] r :=
  exists_concat

theorem landed_concat : Landed (h ++ [r]) v ↔ Landed h v ∨ Seen v [.touchdown] r :=
  exists_concat

theorem decelerated_concat : Decelerated (h ++ [r]) v ↔ Decelerated h v ∨ Seen v [.decelerate] r :=
  exists_concat

theorem blocked_concat :
    Blocked (h ++ [r]) v ↔ Seen v [.blocked] r ∨ (Blocked h v ∧ ¬ Seen v [.exit, .left] r) :=
  since_concat

theorem occupied_concat :
    Occupied (h ++ [r]) v ↔ Seen v [.threshold, .touchdown, .decelerate, .blocked] r ∨
      (Occupied h v ∧ ¬ Seen v [.exit, .left] r) :=
  since_concat

theorem incursion_concat :
    Incursion (h ++ [r]) v ↔
      ((Seen v [.touchdown] r ∧ ¬ Cleared h v) ∨ Seen v [.wrongSurface] r) ∨
        (Incursion h v ∧ ¬ Seen v [.exit, .left] r) :=
  after_concat

theorem ended_concat : Ended (h ++ [r]) v ↔ Ended h v ∨ Seen v [.exit, .left] r :=
  exists_concat

theorem reevaluate_concat :
    Reevaluate (h ++ [r]) v ↔ (Seen v [.withhold] r ∧ ¬ Spent h v) ∨
      (Reevaluate h v ∧ ¬ (SeenIf v [.clear] (·.says.runway) r ∧ ¬ Spent h v)) :=
  between_concat

theorem alignInform_concat :
    AlignInform (h ++ [r]) v ↔ Seen v [.misaligned] r ∨ (AlignInform h v ∧ ¬ Seen v [.inform] r) :=
  since_concat

theorem alignControl_concat :
    AlignControl (h ++ [r]) v ↔
      Seen v [.misaligned] r ∨ (AlignControl h v ∧ ¬ Seen v [.goAround, .change, .aligned] r) :=
  since_concat

theorem turn_concat :
    TurnDue (h ++ [r]) v ↔
      SeenIf v [.require] (·.needs.turn) r ∨ (TurnDue h v ∧ ¬ Seen v [.turnOff] r) :=
  since_concat

theorem hold_concat :
    HoldDue (h ++ [r]) v ↔ SeenIf v [.require] (·.needs.hold) r ∨
      (HoldDue h v ∧ ¬ SeenIf v [.turnOff, .taxi] (·.says.hold) r) :=
  since_concat

theorem taxi_concat :
    TaxiDue (h ++ [r]) v ↔
      SeenIf v [.require] (·.needs.taxi) r ∨ (TaxiDue h v ∧ ¬ Seen v [.taxi] r) :=
  since_concat

theorem enter_concat :
    EnterDue (h ++ [r]) v ↔ SeenIf v [.require] (·.needs.enter) r ∨
      (EnterDue h v ∧ ¬ SeenIf v [.taxi] (·.says.enter) r) :=
  since_concat

theorem ground_concat :
    GroundDue (h ++ [r]) v ↔ SeenIf v [.require] (·.needs.intersection) r ∨
      (GroundDue h v ∧ ¬ Seen v [.protectGround] r) :=
  since_concat

theorem local_concat :
    LocalDue (h ++ [r]) v ↔ SeenIf v [.require] (·.needs.intersection) r ∨
      (LocalDue h v ∧ ¬ Seen v [.protectLocal] r) :=
  since_concat

theorem readback_concat :
    ReadbackDue (h ++ [r]) v ↔
      (SeenIf v [.turnOff, .taxi] (·.says.hold) r ∨ SeenIf v [.readback] (!·.says.correct) r) ∨
      (ReadbackDue h v ∧ ¬ SeenIf v [.readback] Judgment.heard r) :=
  since_concat

theorem request_concat :
    RequestDue (h ++ [r]) v ↔
      (Seen v [.acknowledge, .readback, .noReply] r ∧ ¬ SeenIf v [.readback] Judgment.heard r ∧
        (ReadbackDue h v ∨ SeenIf v [.readback] (!·.says.correct) r)) ∨
      (RequestDue h v ∧ ¬ (Seen v [.request] r ∨ SeenIf v [.readback] Judgment.heard r)) :=
  after_concat

theorem ack_concat :
    AckDue (h ++ [r]) v ↔ Seen v Act.instructions r ∨
      (AckDue h v ∧
        ¬ (SeenIf v [.acknowledge] (·.says.ident) r ∨ SeenIf v [.readback] Judgment.heard r)) :=
  since_concat

theorem failed_concat {t : Test} :
    Failed (h ++ [r]) v t ↔
      (r.visit = v ∧ r.mode = .observe ∧ ¬ Meets h v r.judgment r.act t) ∨ Failed h v t := by
  unfold Failed
  rw [after_concat]
  simp

end concat

theorem trace_concat (v : Visit) (h : List Record) (r : Record) :
    trace v (h ++ [r]) = absorb v (trace v h) r := by
  simp [trace, List.foldl_append]

theorem run_concat (v : Visit) (h : List Record) (r : Record) :
    run v (h ++ [r]) =
      if r.visit = v then (step (run v h) r.mode r.act r.judgment).1 else run v h := by
  simp only [run, trace_concat, absorb]
  split <;> rfl

theorem replies_concat (v : Visit) (h : List Record) (r : Record) :
    replies v (h ++ [r]) =
      replies v h ++ (if r.visit = v then [assess (run v h) r.act r.judgment] else []) := by
  simp only [replies, run, trace_concat, absorb]
  split <;> simp [step]

theorem Tests.record_get (e f : Tests) (t : Test) :
    (e.record f).get t = (e.get t || !f.get t) := by
  cases t <;> rfl

theorem Tests.ok_iff (f : Tests) : f.ok = true ↔ ∀ t, f.get t = true := by
  constructor
  · intro ok t
    simp only [Tests.ok, Bool.and_eq_true] at ok
    cases t <;> simp [Tests.get, ok]
  · intro all
    simp only [Tests.ok, Bool.and_eq_true, and_assoc]
    exact ⟨all .fresh, all .runway, all .runwayFirst, all .shortened, all .change, all .unseen,
      all .traffic, all .alignment, all .separation, all .luaw, all .wake, all .geometry,
      all .thresholdAuthority, all .threshold, all .authority, all .goAround, all .crossed,
      all .surface, all .hold, all .ident, all .readback, all .exitDuties, all .transfer⟩

theorem Tests.any_iff (f : Tests) : f.any = true ↔ ∃ t, f.get t = true := by
  constructor
  · intro any
    simp only [Tests.any, Bool.or_eq_true, or_assoc] at any
    rcases any with (e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e |
      e | e | e | e) <;>
      first
        | exact ⟨.fresh, e⟩
        | exact ⟨.runway, e⟩
        | exact ⟨.runwayFirst, e⟩
        | exact ⟨.shortened, e⟩
        | exact ⟨.change, e⟩
        | exact ⟨.unseen, e⟩
        | exact ⟨.traffic, e⟩
        | exact ⟨.alignment, e⟩
        | exact ⟨.separation, e⟩
        | exact ⟨.luaw, e⟩
        | exact ⟨.wake, e⟩
        | exact ⟨.geometry, e⟩
        | exact ⟨.thresholdAuthority, e⟩
        | exact ⟨.threshold, e⟩
        | exact ⟨.authority, e⟩
        | exact ⟨.goAround, e⟩
        | exact ⟨.crossed, e⟩
        | exact ⟨.surface, e⟩
        | exact ⟨.hold, e⟩
        | exact ⟨.ident, e⟩
        | exact ⟨.readback, e⟩
        | exact ⟨.exitDuties, e⟩
        | exact ⟨.transfer, e⟩
  · rintro ⟨t, e⟩
    cases t <;> simp_all [Tests.any, Tests.get]

/-- Each flag has its meaning on the history, and the evidence holds the failed tests. -/
structure Represents (v : Visit) (h : List Record) (s : Flags) : Prop where
  cleared : s.authority.cleared = true ↔ Cleared h v
  goAround : s.authority.goAround = true ↔ GoAround h v
  spent : s.authority.spent = true ↔ Spent h v
  crossed : s.physical.crossed = true ↔ Crossed h v
  landed : s.physical.landed = true ↔ Landed h v
  rolled : s.physical.rolled = true ↔ Decelerated h v
  blocked : s.physical.blocked = true ↔ Blocked h v
  occupied : s.physical.occupied = true ↔ Occupied h v
  incursion : s.physical.incursion = true ↔ Incursion h v
  ended : s.physical.ended = true ↔ Ended h v
  reevaluate : s.duties.reevaluate = true ↔ Reevaluate h v
  inform : s.duties.inform = true ↔ AlignInform h v
  control : s.duties.control = true ↔ AlignControl h v
  turn : s.duties.turn = true ↔ TurnDue h v
  hold : s.duties.hold = true ↔ HoldDue h v
  taxi : s.duties.taxi = true ↔ TaxiDue h v
  enter : s.duties.enter = true ↔ EnterDue h v
  ground : s.duties.ground = true ↔ GroundDue h v
  tower : s.duties.tower = true ↔ LocalDue h v
  readback : s.duties.readback = true ↔ ReadbackDue h v
  request : s.duties.request = true ↔ RequestDue h v
  ack : s.duties.ack = true ↔ AckDue h v
  failed : ∀ t, s.evidence.get t = true ↔ Failed h v t

section checks

variable {v : Visit} {h : List Record} {s : Flags}

theorem assess_of (rep : Represents v h s) (a : Act) (j : Judgment) (t : Test) :
    (assess s a j).get t = true ↔ Meets h v j a t := by
  cases a <;> cases t <;>
    simp [assess, Tests.get, Meets, AlignmentDue, ExitDue, Duties.exitDue, Act.replies,
      and_assoc, Decidable.imp_iff_not_or, ← rep.spent, ← rep.inform, ← rep.control,
      ← rep.cleared, ← rep.goAround, ← rep.crossed, ← rep.turn, ← rep.hold, ← rep.taxi,
      ← rep.enter, ← rep.ground, ← rep.tower, ← rep.readback]

theorem permitted_of (rep : Represents v h s) (a : Act) (j : Judgment) :
    (assess s a j).ok = true ↔ Permitted h v a j := by
  rw [Tests.ok_iff]
  exact forall_congr' fun t => assess_of rep a j t

end checks

theorem initial_represents (v : Visit) : Represents v [] initial := by
  constructor
  case failed =>
    intro t
    cases t <;> simp [initial, Tests.none, Tests.get, Failed, After]
  all_goals
    simp [initial, Cleared, GoAround, Spent, Crossed, Landed, Decelerated, Blocked, Occupied,
      Incursion, Ended, Reevaluate, AlignInform, AlignControl, TurnDue, HoldDue, TaxiDue,
      EnterDue, GroundDue, LocalDue, ReadbackDue, RequestDue, AckDue, Since, After, Between]

theorem represents_concat {v : Visit} {h : List Record} {s : Flags} (rep : Represents v h s)
    (r : Record) :
    Represents v (h ++ [r]) (if r.visit = v then (step s r.mode r.act r.judgment).1 else s) := by
  obtain ⟨w, m, a, j⟩ := r
  by_cases same : w = v
  · subst same
    cases m
    · constructor
      case failed =>
        intro t
        simp [step, failed_concat, rep.failed t]
      all_goals
        simp [step, cleared_concat, goAround_concat, spent_concat,
          crossed_concat, landed_concat, decelerated_concat, blocked_concat, occupied_concat,
          incursion_concat, ended_concat,
          reevaluate_concat, alignInform_concat, alignControl_concat, turn_concat, hold_concat,
          taxi_concat,
          enter_concat, ground_concat, local_concat, readback_concat, request_concat, ack_concat,
          Act.instructions, Judgment.heard, Seen, SeenIf,
          ← rep.cleared, ← rep.goAround, ← rep.spent, ← rep.crossed, ← rep.landed, ← rep.rolled,
          ← rep.blocked, ← rep.occupied, ← rep.incursion, ← rep.ended, ← rep.reevaluate,
          ← rep.inform, ← rep.control, ← rep.turn, ← rep.hold, ← rep.taxi, ← rep.enter,
          ← rep.ground, ← rep.tower, ← rep.readback, ← rep.request, ← rep.ack]
    · constructor
      case failed =>
        intro t
        simp only [step, next, ite_true, Tests.record_get, failed_concat, ← rep.failed t,
          ← assess_of rep a j t]
        cases s.evidence.get t <;> cases (assess s a j).get t <;> simp
      all_goals
        simp [step, next, Act.endsClearance, Act.endsApproach, Act.away, Act.instructs,
          or_assoc, and_assoc, Decidable.imp_iff_not_or,
          cleared_concat, goAround_concat, spent_concat,
          crossed_concat, landed_concat, decelerated_concat, blocked_concat, occupied_concat,
          incursion_concat, ended_concat,
          reevaluate_concat, alignInform_concat, alignControl_concat, turn_concat, hold_concat,
          taxi_concat,
          enter_concat, ground_concat, local_concat, readback_concat, request_concat, ack_concat,
          Act.instructions, Judgment.heard, Seen, SeenIf,
          ← rep.cleared, ← rep.goAround, ← rep.spent, ← rep.crossed, ← rep.landed, ← rep.rolled,
          ← rep.blocked, ← rep.occupied, ← rep.incursion, ← rep.ended, ← rep.reevaluate,
          ← rep.inform, ← rep.control, ← rep.turn, ← rep.hold, ← rep.taxi, ← rep.enter,
          ← rep.ground, ← rep.tower, ← rep.readback, ← rep.request, ← rep.ack]
  · constructor
    case failed =>
      intro t
      simp [same, failed_concat, rep.failed t]
    all_goals
      simp [same, cleared_concat, goAround_concat, spent_concat,
        crossed_concat, landed_concat, decelerated_concat, blocked_concat, occupied_concat,
          incursion_concat, ended_concat,
        reevaluate_concat, alignInform_concat, alignControl_concat, turn_concat, hold_concat,
          taxi_concat,
        enter_concat, ground_concat, local_concat, readback_concat, request_concat, ack_concat,
        Seen, SeenIf,
        ← rep.cleared, ← rep.goAround, ← rep.spent, ← rep.crossed, ← rep.landed, ← rep.rolled,
        ← rep.blocked, ← rep.occupied, ← rep.incursion, ← rep.ended, ← rep.reevaluate,
        ← rep.inform, ← rep.control, ← rep.turn, ← rep.hold, ← rep.taxi, ← rep.enter,
        ← rep.ground, ← rep.tower, ← rep.readback, ← rep.request, ← rep.ack]

/-- The flags after any chronological history. -/
theorem run_represents (v : Visit) (h : List Record) : Represents v h (run v h) := by
  induction h using Issued.concat_induction with
  | nil => exact initial_represents v
  | concat h r ih =>
    rw [run_concat]
    exact represents_concat ih r

/-- The status words: authority, occupancy, incursion, duties, release, and evidence. -/
structure StatusMeans (v : Visit) (h : List Record) (st : Status) : Prop where
  cleared : st.cleared = true ↔ Cleared h v
  occupied : st.occupied = true ↔ Occupied h v
  incursion : st.incursion = true ↔ Incursion h v
  duty : st.duty = true ↔ DutyDue h v
  released : st.released = true ↔ Released h v
  evidence : st.evidence = true ↔ Evidence h v

theorem status_of {v : Visit} {h : List Record} {s : Flags} (rep : Represents v h s) :
    StatusMeans v h s.status := by
  constructor
  case evidence => simp only [Flags.status, Tests.any_iff, Evidence, rep.failed]
  all_goals
    simp [Flags.status, Duties.any, DutyDue, AlignmentDue, Released, or_assoc, and_assoc,
      ← rep.cleared, ← rep.occupied, ← rep.incursion, ← rep.ended, ← rep.reevaluate,
      ← rep.inform, ← rep.control, ← rep.turn, ← rep.hold, ← rep.taxi, ← rep.enter,
      ← rep.ground, ← rep.tower, ← rep.readback, ← rep.request, ← rep.ack]

section agreement

variable (v : Visit) (h : List Record)

/-- Each test of each act, after any history. -/
theorem assess_iff (a : Act) (j : Judgment) (t : Test) :
    (assess (run v h) a j).get t = true ↔ Meets h v j a t :=
  assess_of (run_represents v h) a j t

theorem permitted_iff (a : Act) (j : Judgment) :
    (assess (run v h) a j).ok = true ↔ Permitted h v a j :=
  permitted_of (run_represents v h) a j

/-- The evidence after any history: exactly the tests that an observed record failed. -/
theorem failed_iff (t : Test) : (run v h).evidence.get t = true ↔ Failed h v t :=
  (run_represents v h).failed t

/-- Authority, occupancy, incursion, duties, release, and evidence, after any history. -/
theorem status_iff : StatusMeans v h (run v h).status :=
  status_of (run_represents v h)

/-- The reply to the record at position `n` evaluates the tests on the records before it. -/
theorem replies_take_succ {n : Nat} (lt : n < h.length) :
    replies v (h.take (n + 1)) =
      replies v (h.take n) ++
        (if h[n].visit = v then [assess (run v (h.take n)) h[n].act h[n].judgment] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, replies_concat]

/-- Later records never change an earlier reply. -/
theorem replies_prefix (t : List Record) : replies v h <+: replies v (h ++ t) := by
  induction t using Issued.concat_induction with
  | nil => simp
  | concat t r ih =>
    rw [← List.append_assoc, replies_concat]
    exact ih.trans (List.prefix_append _ _)

/-- At every prefix: the flags, every finding of every act, and the status. -/
theorem prefix_agrees (n : Nat) (a : Act) (j : Judgment) (t : Test) :
    Represents v (h.take n) (run v (h.take n)) ∧
      ((assess (run v (h.take n)) a j).get t = true ↔ Meets (h.take n) v j a t) ∧
      StatusMeans v (h.take n) (run v (h.take n)).status :=
  ⟨run_represents v _, assess_iff v _ a j t, status_iff v _⟩

end agreement

section projection

theorem trace_filter (v : Visit) (h : List Record) :
    trace v (h.filter fun r => r.visit = v) = trace v h := by
  induction h using Issued.concat_induction with
  | nil => rfl
  | concat h r ih =>
    rw [List.filter_append, trace_concat]
    by_cases k : r.visit = v
    · simp [k, trace_concat, ih]
    · simp [k, ih, absorb]

theorem run_filter (v : Visit) (h : List Record) :
    run v (h.filter fun r => r.visit = v) = run v h := by
  rw [run, trace_filter, run]

theorem replies_filter (v : Visit) (h : List Record) :
    replies v (h.filter fun r => r.visit = v) = replies v h := by
  rw [replies, trace_filter, replies]

/-- Two interleavings with the same records of `v` give `v` the same flags and replies, the same
status and evidence, and the same tests of every act. -/
theorem interleaving {h₁ h₂ : List Record} (v : Visit)
    (same : (h₁.filter fun r => r.visit = v) = h₂.filter fun r => r.visit = v) :
    run v h₁ = run v h₂ ∧ replies v h₁ = replies v h₂ ∧
      (Cleared h₁ v ↔ Cleared h₂ v) ∧ (Occupied h₁ v ↔ Occupied h₂ v) ∧
      (Incursion h₁ v ↔ Incursion h₂ v) ∧ (DutyDue h₁ v ↔ DutyDue h₂ v) ∧
      (Released h₁ v ↔ Released h₂ v) ∧ (∀ t, Failed h₁ v t ↔ Failed h₂ v t) ∧
      ∀ a j t, Meets h₁ v j a t ↔ Meets h₂ v j a t := by
  have flags : run v h₁ = run v h₂ := by rw [← run_filter v h₁, same, run_filter]
  have s₁ := status_iff v h₁
  have s₂ := status_iff v h₂
  rw [flags] at s₁
  refine ⟨flags, by rw [← replies_filter v h₁, same, replies_filter], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← s₁.cleared, s₂.cleared]
  · rw [← s₁.occupied, s₂.occupied]
  · rw [← s₁.incursion, s₂.incursion]
  · rw [← s₁.duty, s₂.duty]
  · rw [← s₁.released, s₂.released]
  · intro t
    rw [← failed_iff, ← failed_iff, flags]
  · intro a j t
    rw [← assess_iff, ← assess_iff, flags]

/-- The tests of `v` read only the records of `v`. -/
theorem meets_filter (v : Visit) (h : List Record) (j : Judgment) (a : Act) (t : Test) :
    Meets h v j a t ↔ Meets (h.filter fun r => r.visit = v) v j a t := by
  rw [← assess_iff, ← assess_iff, run_filter]

end projection

section rules

variable {h : List Record} {v : Visit}

/-- A proposal changes neither the flags, nor any test, nor the evidence. -/
theorem propose_inert (w : Visit) (a : Act) (j : Judgment) :
    run v (h ++ [⟨w, .propose, a, j⟩]) = run v h ∧
      (∀ j' a' t, Meets (h ++ [⟨w, .propose, a, j⟩]) v j' a' t ↔ Meets h v j' a' t) ∧
      ∀ t, Failed (h ++ [⟨w, .propose, a, j⟩]) v t ↔ Failed h v t := by
  have flags : run v (h ++ [⟨w, .propose, a, j⟩]) = run v h := by
    rw [run_concat]
    split <;> rfl
  exact ⟨flags, fun j' a' t => by rw [← assess_iff, ← assess_iff, flags],
    fun t => by simp [failed_concat]⟩

/-- An observation is recorded whatever its findings. -/
theorem observe_recorded (a : Act) (j : Judgment) :
    run v (h ++ [⟨v, .observe, a, j⟩]) = next (run v h) a j (assess (run v h) a j) := by
  simp [run_concat, step]

/-- An observed record that fails a test leaves that failure as evidence. -/
theorem failure_recorded {a : Act} {j : Judgment} {t : Test} (fails : ¬ Meets h v j a t) :
    Failed (h ++ [⟨v, .observe, a, j⟩]) v t :=
  failed_concat.mpr (.inl ⟨rfl, rfl, fails⟩)

/-- No later record repairs a failure. -/
theorem evidence_persists {t : Test} (f : Failed h v t) (u : List Record) :
    Failed (h ++ u) v t :=
  after_extend f (by simp)

/-- 3-10-5 and 3-10-6, with the project's rules: the tests of a landing clearance. -/
theorem permitted_clear_iff (j : Judgment) :
    Permitted h v .clear j ↔
      ¬ Spent h v ∧ j.says.runway = true ∧ j.says.runwayFirst = true ∧
        (j.needs.shortened = true → j.says.shortened = true) ∧
        (j.needs.change = true → j.says.change = true) ∧
        (j.needs.unseen = true → j.says.unseen = true) ∧
        (j.needs.traffic = true → j.says.traffic = true) ∧ ¬ AlignmentDue h v ∧
        (j.checks.separated = true ∨ j.checks.anticipated = true) ∧ j.checks.luaw = true ∧
        j.checks.wake = true ∧ j.checks.geometry = true := by
  constructor
  · intro p
    exact ⟨p .fresh, p .runway, p .runwayFirst, p .shortened, p .change, p .unseen, p .traffic,
      p .alignment, p .separation, p .luaw, p .wake, p .geometry⟩
  · rintro ⟨f, rw, r, sh, c, u, tr, al, se, l, w, g⟩ t
    cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- 3-10-5(i): a continue instruction that withholds the clearance. -/
theorem permitted_withhold_iff (j : Judgment) :
    Permitted h v .withhold j ↔ ¬ Spent h v ∧ j.says.runway = true ∧
      j.says.runwayFirst = true ∧ (j.needs.shortened = true → j.says.shortened = true) := by
  constructor
  · intro p
    exact ⟨p .fresh, p .runway, p .runwayFirst, p .shortened⟩
  · rintro ⟨f, rw, r, sh⟩ t
    cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- A threshold passage is endorsed exactly when a landing clearance is in force or a go-around
was instructed or reported, a project finding, and separation was observed at the threshold. -/
theorem permitted_threshold_iff (j : Judgment) :
    Permitted h v .threshold j ↔ (Cleared h v ∨ GoAround h v) ∧ j.checks.threshold = true := by
  constructor
  · intro p
    exact ⟨p .thresholdAuthority, p .threshold⟩
  · rintro ⟨c, x⟩ t
    cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- A touchdown is endorsed exactly when a landing clearance is in force, no go-around was
instructed or reported, and a threshold passage was observed. -/
theorem permitted_touchdown_iff (j : Judgment) :
    Permitted h v .touchdown j ↔ Cleared h v ∧ ¬ GoAround h v ∧ Crossed h v := by
  constructor
  · intro p
    exact ⟨p .authority, p .goAround, p .crossed⟩
  · rintro ⟨c, g, x⟩ t
    cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- An exit is endorsed exactly when no turn-off, hold-short, (b)(2) taxi, or protection duty is
pending. -/
theorem permitted_exit_iff (j : Judgment) : Permitted h v .exit j ↔ ¬ ExitDue h v := by
  constructor
  · intro p
    exact p .exitDuties
  · intro e t
    cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- A transfer to ground control is endorsed exactly when no (b)(1) taxi directions are due. -/
theorem permitted_transfer_iff (j : Judgment) : Permitted h v .transfer j ↔ ¬ TaxiDue h v := by
  constructor
  · intro p
    exact p .transfer
  · intro e t
    cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- 2-4-3: a read back is endorsed exactly when it is correct and carries the identification,
and an acknowledgment exactly when it carries the identification and no correct read back is
due. -/
theorem permitted_replies_iff (j : Judgment) :
    (Permitted h v .readback j ↔ j.says.ident = true ∧ j.says.correct = true) ∧
      (Permitted h v .acknowledge j ↔ j.says.ident = true ∧ ¬ ReadbackDue h v) := by
  constructor
  · constructor
    · intro p
      exact ⟨p .ident, p .readback⟩
    · rintro ⟨i, c⟩ t
      cases t <;> simp only [Meets] <;> first | assumption | trivial
  · constructor
    · intro p
      exact ⟨p .ident, p .readback⟩
    · rintro ⟨i, c⟩ t
      cases t <;> simp only [Meets] <;> first | assumption | trivial

/-- A test that does not concern the act is met. -/
theorem inapplicable_met {a : Act} {t : Test} (j : Judgment) (no : ¬ Applies a t) :
    Meets h v j a t := by
  cases a <;> cases t <;> simp_all [Applies, Meets]

/-- A landing on another surface is never endorsed. -/
theorem wrongSurface_refused (j : Judgment) : ¬ Permitted h v .wrongSurface j :=
  fun p => p .surface

/-- 3-10-5(a): a landing clearance that names another runway is refused, confers no authority
for the visit's runway, ends a clearance in force, leaves the re-evaluation as it was, and
remains as evidence. -/
theorem wrong_runway (j : Judgment) (other : j.says.runway = false) :
    let h' := h ++ [⟨v, .observe, .clear, j⟩]
    ¬ Permitted h v .clear j ∧ ¬ Cleared h' v ∧ (Reevaluate h' v ↔ Reevaluate h v) ∧
      Failed h' v .runway := by
  intro h'
  refine ⟨fun p => by simpa [Meets, other] using p .runway, ?_, ?_,
    failure_recorded (by simp [Meets, other])⟩
  · simp [h', cleared_concat, Seen, SeenIf, other]
  · simp [h', reevaluate_concat, Seen, SeenIf, other]

/-- A go-around instruction, a report of intent, an acknowledgment, a read back, a verification
query, an observation of a missing reply, a readback request, and a transfer to ground control
are no evidence that the aircraft left the runway: they leave occupancy, incursion, and the
positive evidence of an exit or departure as they were. -/
theorem words_not_evidence (a : Act) (spoken : a ∈ [.goAround, .intent, .acknowledge, .readback,
    .verify, .noReply, .request, .transfer]) (j : Judgment) :
    (Occupied (h ++ [⟨v, .observe, a, j⟩]) v ↔ Occupied h v) ∧
      (Incursion (h ++ [⟨v, .observe, a, j⟩]) v ↔ Incursion h v) ∧
      (Ended (h ++ [⟨v, .observe, a, j⟩]) v ↔ Ended h v) := by
  simp at spoken
  rcases spoken with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [occupied_concat, incursion_concat, ended_concat, Seen]

/-- Only an observed exit or departure from the runway environment ends occupancy. -/
theorem occupied_ends {r : Record} (occ : Occupied h v) (gone : ¬ Occupied (h ++ [r]) v) :
    Seen v [.exit, .left] r :=
  Decidable.byContradiction fun stays => gone (occupied_concat.mpr (.inr ⟨occ, stays⟩))

theorem occupied_until (occ : Occupied h v) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.exit, .left] y) : Occupied (h ++ t) v :=
  since_extend occ none

/-- A threshold passage is occupancy whatever its tests found.  Without a landing clearance in
force or a go-around it is a project finding, and without observed separation it is evidence of
3-10-6, after a go-around too. -/
theorem threshold_recorded (j : Judgment) :
    let h' := h ++ [⟨v, .observe, .threshold, j⟩]
    Occupied h' v ∧ (¬ Cleared h v → ¬ GoAround h v → Failed h' v .thresholdAuthority) ∧
      (j.checks.threshold = false → Failed h' v .threshold) :=
  ⟨occupied_concat.mpr (.inl ⟨rfl, rfl, by simp⟩),
    fun off g => failure_recorded (by simp [Meets, off, g]),
    fun miss => failure_recorded (by simp [Meets, miss])⟩

/-- A touchdown without a landing clearance in force is an incursion, occupancy, and permanent
evidence. -/
theorem uncleared_touchdown (off : ¬ Cleared h v) (j : Judgment) :
    let h' := h ++ [⟨v, .observe, .touchdown, j⟩]
    Incursion h' v ∧ Failed h' v .authority ∧ Occupied h' v :=
  ⟨incursion_concat.mpr (.inl (.inl ⟨⟨rfl, rfl, by simp⟩, off⟩)),
    failure_recorded (by simp [Meets, off]), occupied_concat.mpr (.inl ⟨rfl, rfl, by simp⟩)⟩

/-- An incursion persists until positive evidence of an exit or departure. -/
theorem incursion_persists (inc : Incursion h v) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.exit, .left] y) : Incursion (h ++ t) v :=
  after_extend inc none

/-- A go-around instruction or a report of going around leaves no landing clearance in force:
it ends a clearance, and a later clearance comes after the approach is over. -/
theorem goAround_not_cleared (g : GoAround h v) : ¬ Cleared h v := by
  rintro ⟨b, x, r, rfl, ⟨⟨⟨_, _, clr⟩, _⟩, fresh⟩, none⟩
  obtain ⟨y, m, vis, mode, act⟩ := g
  rcases List.mem_append.mp m with m | m
  · exact fresh ⟨y, m, vis, mode, by simp at act ⊢; rcases act with e | e <;> simp [e]⟩
  · rcases List.mem_cons.mp m with rfl | m
    · simp at act clr
      rcases act with e | e <;> simp [e] at clr
    · exact none y m (.inl ⟨vis, mode, by simp at act ⊢; rcases act with e | e <;> simp [e]⟩)

/-- A landing clearance transmitted after the approach is over confers no authority and leaves
the go-around in force. -/
theorem spent_clear_inert (spent : Spent h v) (j : Judgment) :
    (Cleared (h ++ [⟨v, .observe, .clear, j⟩]) v → Cleared h v) ∧
      (GoAround (h ++ [⟨v, .observe, .clear, j⟩]) v ↔ GoAround h v) := by
  simp [cleared_concat, goAround_concat, spent, Seen, SeenIf]
  intro c _
  exact c

/-- A touchdown after a go-around instruction or a report of going around continues the landing
despite it: evidence of both the go-around and the missing clearance, and an incursion. -/
theorem continued_despite_goAround (g : GoAround h v) (j : Judgment) :
    let h' := h ++ [⟨v, .observe, .touchdown, j⟩]
    Failed h' v .goAround ∧ Failed h' v .authority ∧ Incursion h' v :=
  ⟨failure_recorded (by simp [Meets, g]),
    failure_recorded (by simp [Meets, goAround_not_cleared g]),
    incursion_concat.mpr (.inl (.inl ⟨⟨rfl, rfl, by simp⟩, goAround_not_cleared g⟩))⟩

/-- A touchdown without an observed threshold passage fails `crossed`. -/
theorem touchdown_without_threshold (unseen : ¬ Crossed h v) (j : Judgment) :
    Failed (h ++ [⟨v, .observe, .touchdown, j⟩]) v .crossed :=
  failure_recorded (by simp [Meets, unseen])

/-- 3-10-9: an exit while a turn-off, hold-short, (b)(2) taxi, or protection duty is pending is
refused and is evidence that no later record repairs. -/
theorem exit_early (due : ExitDue h v) (j : Judgment) :
    ¬ Permitted h v .exit j ∧ Failed (h ++ [⟨v, .observe, .exit, j⟩]) v .exitDuties :=
  ⟨fun p => p .exitDuties due, failure_recorded (by simp [Meets, due])⟩

/-- 3-10-9(b)(1): a transfer to ground control while the taxi directions are due is refused and
is evidence.  Directions given later meet the duty and leave the evidence. -/
theorem transfer_early (due : TaxiDue h v) (j j' : Judgment) :
    let h' := h ++ [⟨v, .observe, .transfer, j⟩]
    ¬ Permitted h v .transfer j ∧ Failed h' v .transfer ∧
      ¬ TaxiDue (h' ++ [⟨v, .observe, .taxi, j'⟩]) v ∧
      Failed (h' ++ [⟨v, .observe, .taxi, j'⟩]) v .transfer := by
  intro h'
  have f : Failed h' v .transfer := failure_recorded (by simp [Meets, due])
  refine ⟨fun p => p .transfer due, f, ?_, evidence_persists f _⟩
  simp [taxi_concat, Seen, SeenIf]

/-- A blocked exit holds the runway: release excludes it. -/
theorem released_not_blocked (rel : Released h v) : ¬ Blocked h v := by
  rintro ⟨b, x, r, eq, start, none⟩
  apply rel.2.1
  refine ⟨b, x, r, eq, ?_, none⟩
  obtain ⟨vis, mode, act⟩ := start
  exact ⟨vis, mode, by simp at act ⊢; simp [act]⟩

/-- 3-10-6: a clearance on the anticipation check alone passes the separation test, and a
threshold passage without observed separation is still evidence.  The prediction proves no
separation at the threshold. -/
theorem prediction_insufficient (j j' : Judgment) (ahead : j.checks.anticipated = true)
    (missed : j'.checks.threshold = false) :
    Meets h v j .clear .separation ∧
      Failed (h ++ [⟨v, .observe, .clear, j⟩, ⟨v, .observe, .threshold, j'⟩]) v .threshold := by
  refine ⟨.inr ahead, ?_⟩
  have f := failure_recorded (h := h ++ [⟨v, .observe, .clear, j⟩]) (v := v) (a := .threshold)
    (j := j') (t := .threshold) (by simp [Meets, missed])
  simpa using f

/-- 3-10-8: only a landing clearance that names the visit's runway, transmitted while the
approach is not over, ends the duty to re-evaluate. -/
theorem reevaluate_ends {r : Record} (due : Reevaluate h v) (gone : ¬ Reevaluate (h ++ [r]) v) :
    SeenIf v [.clear] (·.says.runway) r ∧ ¬ Spent h v :=
  Decidable.byContradiction fun stays => gone (reevaluate_concat.mpr (.inr ⟨due, stays⟩))

/-- A landing clearance transmitted after the approach is over leaves the re-evaluation due. -/
theorem stale_clear_keeps (spent : Spent h v) (due : Reevaluate h v) (j : Judgment) :
    Reevaluate (h ++ [⟨v, .observe, .clear, j⟩]) v :=
  reevaluate_concat.mpr (.inr ⟨due, fun ⟨_, fresh⟩ => fresh spent⟩)

theorem withhold_opens (fresh : ¬ Spent h v) (j : Judgment) :
    Reevaluate (h ++ [⟨v, .observe, .withhold, j⟩]) v :=
  reevaluate_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, fresh⟩)

/-- A continue instruction after the approach is over opens no re-evaluation. -/
theorem spent_withhold_inert (spent : Spent h v) (j : Judgment) :
    Reevaluate (h ++ [⟨v, .observe, .withhold, j⟩]) v ↔ Reevaluate h v := by
  simp [reevaluate_concat, spent, Seen, SeenIf]

/-- A go-around instruction, a report of going around, a runway change, a touchdown, a landing
on another surface, an exit, or a departure from the runway environment discharges no duty.  A
go-around instruction and a runway change are the control instruction after a misalignment,
and only that duty ends with them. -/
theorem duties_kept (a : Act)
    (ending : a ∈ [Act.goAround, .intent, .change, .touchdown, .wrongSurface, .exit, .left])
    (j : Judgment) :
    let h' := h ++ [⟨v, .observe, a, j⟩]
    (Reevaluate h v → Reevaluate h' v) ∧ (AlignInform h v → AlignInform h' v) ∧
      (a ≠ .goAround → a ≠ .change → AlignControl h v → AlignControl h' v) ∧
      (TurnDue h v → TurnDue h' v) ∧ (HoldDue h v → HoldDue h' v) ∧
      (TaxiDue h v → TaxiDue h' v) ∧ (EnterDue h v → EnterDue h' v) ∧
      (GroundDue h v → GroundDue h' v) ∧ (LocalDue h v → LocalDue h' v) ∧
      (ReadbackDue h v → ReadbackDue h' v) ∧ (RequestDue h v → RequestDue h' v) ∧
      (AckDue h v → AckDue h' v) := by
  intro h'
  simp at ending
  rcases ending with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h', reevaluate_concat, alignInform_concat, alignControl_concat, turn_concat,
      hold_concat, taxi_concat, enter_concat, ground_concat, local_concat, readback_concat,
      request_concat, ack_concat, Act.instructions, Seen, SeenIf]

/-- A runway change ends this visit's clearance and its need for a control instruction after a
misalignment, makes an acknowledgment due, and keeps every other duty, the occupancy, and the
incursion. -/
theorem change_keeps (j : Judgment) :
    let h' := h ++ [⟨v, .observe, .change, j⟩]
    ¬ Cleared h' v ∧ ¬ AlignControl h' v ∧ AckDue h' v ∧ Spent h' v ∧
      (Reevaluate h' v ↔ Reevaluate h v) ∧ (AlignInform h' v ↔ AlignInform h v) ∧
      (TurnDue h' v ↔ TurnDue h v) ∧ (HoldDue h' v ↔ HoldDue h v) ∧
      (TaxiDue h' v ↔ TaxiDue h v) ∧ (EnterDue h' v ↔ EnterDue h v) ∧
      (GroundDue h' v ↔ GroundDue h v) ∧ (LocalDue h' v ↔ LocalDue h v) ∧
      (ReadbackDue h' v ↔ ReadbackDue h v) ∧ (RequestDue h' v ↔ RequestDue h v) ∧
      (Occupied h' v ↔ Occupied h v) ∧ (Incursion h' v ↔ Incursion h v) := by
  intro h'
  simp [h', cleared_concat, reevaluate_concat, alignControl_concat, alignInform_concat,
    turn_concat, hold_concat, taxi_concat, enter_concat, ground_concat, local_concat,
    readback_concat, request_concat, ack_concat, spent_concat, occupied_concat,
    incursion_concat, Act.instructions, Seen, SeenIf]

/-- 3-10-5(d): an observed misalignment opens both parts of the duty. -/
theorem misaligned_opens (j : Judgment) :
    AlignInform (h ++ [⟨v, .observe, .misaligned, j⟩]) v ∧
      AlignControl (h ++ [⟨v, .observe, .misaligned, j⟩]) v :=
  ⟨alignInform_concat.mpr (.inl ⟨rfl, rfl, by simp⟩),
    alignControl_concat.mpr (.inl ⟨rfl, rfl, by simp⟩)⟩

/-- 3-10-5(d): until a go-around instruction, a runway change, or a verified alignment, the duty
stays, and a landing clearance fails its test `alignment`.  A verification query, an
acknowledgment, the pilot's report of going around, the information to the pilot, and a landing
clearance end nothing. -/
theorem query_insufficient (due : AlignControl h v) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.goAround, .change, .aligned] y) :
    AlignmentDue (h ++ t) v ∧ ∀ j, ¬ Permitted (h ++ t) v .clear j :=
  have later : AlignmentDue (h ++ t) v := .inr (since_extend due none)
  ⟨later, fun _ p => p .alignment later⟩

/-- 3-10-5(d): without the information to the pilot the duty stays. -/
theorem inform_required (due : AlignInform h v) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.inform] y) :
    AlignmentDue (h ++ t) v ∧ ∀ j, ¬ Permitted (h ++ t) v .clear j :=
  have later : AlignmentDue (h ++ t) v := .inl (since_extend due none)
  ⟨later, fun _ p => p .alignment later⟩

/-- 3-10-5(d): the information to the pilot and then a go-around, a runway change, or a verified
alignment resolve the duty. -/
theorem alignment_resolved (c : Act) (control : c ∈ [.goAround, .change, .aligned])
    (j₁ j₂ j₃ : Judgment) :
    ¬ AlignmentDue (h ++ [⟨v, .observe, .misaligned, j₁⟩, ⟨v, .observe, .inform, j₂⟩,
      ⟨v, .observe, c, j₃⟩]) v := by
  have split : h ++ [⟨v, .observe, .misaligned, j₁⟩, ⟨v, .observe, .inform, j₂⟩,
      ⟨v, .observe, c, j₃⟩] =
      ((h ++ [⟨v, .observe, .misaligned, j₁⟩]) ++ [⟨v, .observe, .inform, j₂⟩]) ++
        [⟨v, .observe, c, j₃⟩] := by simp
  rw [split]
  simp at control
  rcases control with rfl | rfl | rfl <;>
    simp only [AlignmentDue, alignInform_concat, alignControl_concat] <;> simp [Seen]

/-- 3-10-9(a), (d): a turn-off instruction or taxi directions with a hold short meet the
hold-short duty and make its readback due. -/
theorem hold_opens_readback (a : Act) (given : a ∈ [Act.turnOff, .taxi]) (j : Judgment)
    (held : j.says.hold = true) :
    ¬ HoldDue (h ++ [⟨v, .observe, a, j⟩]) v ∧ ReadbackDue (h ++ [⟨v, .observe, a, j⟩]) v := by
  simp at given
  rcases given with rfl | rfl <;> simp [hold_concat, readback_concat, Seen, SeenIf, held]

/-- 2-4-3 and 3-10-9(d): an acknowledgment while a correct read back is due, of a hold short or
after an incorrect read back, is refused and is evidence.  The read back stays due, and the
request becomes due. -/
theorem acknowledge_no_readback (j : Judgment) (due : ReadbackDue h v) :
    let h' := h ++ [⟨v, .observe, .acknowledge, j⟩]
    ReadbackDue h' v ∧ RequestDue h' v ∧ Failed h' v .readback :=
  ⟨readback_concat.mpr (.inr ⟨due, by simp [SeenIf, Seen]⟩),
    request_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, by simp [SeenIf, Seen], .inl due⟩),
    failure_recorded (by simp [Meets, due])⟩

/-- 3-10-9(d): the controller's observation that the expected reply is missing makes the
request due while the readback is due, with no elapsed time. -/
theorem noReply_requests (j : Judgment) (due : ReadbackDue h v) :
    let h' := h ++ [⟨v, .observe, .noReply, j⟩]
    ReadbackDue h' v ∧ RequestDue h' v :=
  ⟨readback_concat.mpr (.inr ⟨due, by simp [SeenIf, Seen]⟩),
    request_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, by simp [SeenIf, Seen], .inl due⟩)⟩

/-- 2-4-3: a read back that is incorrect or lacks the identification leaves the readback due
and makes the request due, and a correct one with the identification meets both. -/
theorem readback_heard (j : Judgment) (due : ReadbackDue h v) :
    let h' := h ++ [⟨v, .observe, .readback, j⟩]
    (j.heard = false → ReadbackDue h' v ∧ RequestDue h' v) ∧
      (j.heard = true → ¬ ReadbackDue h' v ∧ ¬ RequestDue h' v) := by
  intro h'
  constructor
  · intro deaf
    exact ⟨readback_concat.mpr (.inr ⟨due, by simp [SeenIf, deaf]⟩),
      request_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, by simp [SeenIf, deaf], .inl due⟩)⟩
  · intro heard
    have c : j.says.correct = true := by
      simp only [Judgment.heard, Bool.and_eq_true] at heard
      exact heard.1
    simp [h', readback_concat, request_concat, Seen, SeenIf, heard, c]

/-- 2-4-3: every clearance or instruction makes an acknowledgment due. -/
theorem acknowledgment_due (a : Act) (instr : a ∈ Act.instructions) (j : Judgment) :
    AckDue (h ++ [⟨v, .observe, a, j⟩]) v :=
  ack_concat.mpr (.inl ⟨rfl, rfl, instr⟩)

/-- 2-4-3: an incorrect read back leaves the acknowledgment due, makes a correct read back and
the request due, and is evidence. -/
theorem incorrect_readback (j : Judgment) (wrong : j.says.correct = false) (due : AckDue h v) :
    let h' := h ++ [⟨v, .observe, .readback, j⟩]
    AckDue h' v ∧ ReadbackDue h' v ∧ RequestDue h' v ∧ Failed h' v .readback :=
  ⟨ack_concat.mpr (.inr ⟨due, by simp [SeenIf, Seen, Judgment.heard, wrong]⟩),
    readback_concat.mpr (.inl (.inr ⟨⟨rfl, rfl, by simp⟩, by simp [wrong]⟩)),
    request_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, by simp [SeenIf, Judgment.heard, wrong],
      .inr ⟨⟨rfl, rfl, by simp⟩, by simp [wrong]⟩⟩),
    failure_recorded (by simp [Meets, wrong])⟩

/-- 2-4-3: a reply without the identification leaves the acknowledgment due and is evidence. -/
theorem reply_without_ident (a : Act) (reply : a ∈ [Act.acknowledge, .readback]) (j : Judgment)
    (anon : j.says.ident = false) (due : AckDue h v) :
    let h' := h ++ [⟨v, .observe, a, j⟩]
    AckDue h' v ∧ Failed h' v .ident := by
  simp at reply
  rcases reply with rfl | rfl <;>
    exact ⟨ack_concat.mpr (.inr ⟨due, by simp [SeenIf, Seen, Judgment.heard, anon]⟩),
      failure_recorded (by simp [Meets, anon])⟩

/-- 3-10-9: each requirement of a `require` record opens its duty. -/
theorem require_opens (j : Judgment) :
    (j.needs.turn = true → TurnDue (h ++ [⟨v, .observe, .require, j⟩]) v) ∧
      (j.needs.hold = true → HoldDue (h ++ [⟨v, .observe, .require, j⟩]) v) ∧
      (j.needs.taxi = true → TaxiDue (h ++ [⟨v, .observe, .require, j⟩]) v) ∧
      (j.needs.enter = true → EnterDue (h ++ [⟨v, .observe, .require, j⟩]) v) ∧
      (j.needs.intersection = true → GroundDue (h ++ [⟨v, .observe, .require, j⟩]) v ∧
        LocalDue (h ++ [⟨v, .observe, .require, j⟩]) v) :=
  ⟨fun n => turn_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, n⟩),
    fun n => hold_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, n⟩),
    fun n => taxi_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, n⟩),
    fun n => enter_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, n⟩),
    fun n => ⟨ground_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, n⟩),
      local_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, n⟩)⟩⟩

/-- 3-10-9(c): protection by one controller leaves the other's duty. -/
theorem protection_by_both (j : Judgment) (due : GroundDue h v ∧ LocalDue h v) :
    LocalDue (h ++ [⟨v, .observe, .protectGround, j⟩]) v ∧
      GroundDue (h ++ [⟨v, .observe, .protectLocal, j⟩]) v :=
  ⟨local_concat.mpr (.inr ⟨due.2, by simp [Seen]⟩),
    ground_concat.mpr (.inr ⟨due.1, by simp [Seen]⟩)⟩

theorem released_needs_evidence (rel : Released h v) : ∃ r ∈ h, Seen v [.exit, .left] r :=
  rel.1

end rules

end Demos.ATC.Approach
