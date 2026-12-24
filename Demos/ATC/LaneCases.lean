module

public import Demos.ATC.LaneProgress

@[expose] public section

/-! Cases of the lane decision.  A tug tows an aircraft from a gate at end `a`, and an inspection
van waits at end `b`.  Each waiting vehicle blocks the other's exit until one of them moves into
a passing place.  Histories list events newest first. -/

namespace Demos.ATC.Lane.Cases

def clock : Clock := ⟨100, 30⟩

/-- The tug at end `a`, with movement area entry authority and a free far end. -/
def tug : Request :=
  { id := 7, side := .a, clearance := .entry, located := true, vehicle := true, ranked := true,
    exit := .free, asOf := 95 }

/-- The van at end `b`. -/
def van : Request := { tug with id := 9, side := .b }

/-- A second tug at end `a`. -/
def tug₂ : Request := { tug with id := 11 }

/-- The tug while the van waits at end `b`. -/
def tugBlocked : Request := { tug with exit := .blocked }

/-- The van while the tug waits at end `a`. -/
def vanBlocked : Request := { van with exit := .blocked }

def opened : List Event := [.reopen]

theorem eligible_tug : Eligible clock tug := (reason_ok _ _).mp (by decide)

theorem eligible_van : Eligible clock van := (reason_ok _ _).mp (by decide)

theorem free_opened : Free opened := (run_represents _).free_iff.mp (by decide)

/-! ## Missing data -/

/-- Each missing fact withholds the segment and is named. -/
theorem missing :
    reason clock { tug with clearance := .pushback } = .clearance ∧
    reason clock { tug with clearance := .none } = .clearance ∧
    reason clock { tug with located := false } = .position ∧
    reason clock { tug with vehicle := false } = .vehicle ∧
    reason clock { tug with ranked := false } = .priority ∧
    reason clock { tug with exit := .unknown } = .exit ∧
    reason clock tugBlocked = .exit ∧
    reason clock { tug with asOf := 60 } = .stale ∧
    reason clock { tug with asOf := 101 } = .stale ∧
    reason clock { tug with id := 0 } = .identity ∧
    reason clock tug = .ok := by
  decide

/-- Pushback approval at the gate grants no entry, and the van later in the list is served. -/
theorem pushback :
    decision (run opened) clock [{ tug with clearance := .pushback }] = .none ∧
    decision (run opened) clock [{ tug with clearance := .pushback }, van] = van.choice := by
  decide

theorem pushback_withheld (x : Request) :
    ¬ Grants opened clock [{ tug with clearance := .pushback }] x := fun g => by
  have := decision_eq (run_represents _) g
  rw [pushback.1] at this
  exact (first_mem g.2).2.identified (congrArg Choice.id this).symm

/-! ## Both exits blocked -/

/-- Neither vehicle can leave the segment at its far end, so neither receives it. -/
theorem deadlock : decision (run opened) clock [tugBlocked, vanBlocked] = .none := by decide

theorem deadlock_withheld (x : Request) : ¬ Grants opened clock [tugBlocked, vanBlocked] x :=
  fun g => by
    have := decision_eq (run_represents _) g
    rw [deadlock] at this
    exact (first_mem g.2).2.identified (congrArg Choice.id this).symm

/-! ## A passing place gives a route through -/

/-- After the van moves into the passing place at end `b`, the caller reports the tug's exit free.
The van comes first in the supplied order and is not eligible, so the tug receives the segment. -/
def towing : List Event := .propose clock [vanBlocked, tug] :: opened

/-- The tug leaves past end `b`. -/
def towed : List Event := .exit 7 .b :: towing

/-- The tug's departure from end `a` frees the van's exit, and the van receives the segment. -/
def inspecting : List Event := .propose clock [van] :: towed

/-- The van leaves past end `a`. -/
def inspected : List Event := .exit 9 .a :: inspecting

theorem passing :
    run towing = ⟨false, 7, .a, false⟩ ∧
    run towed = ⟨false, 0, .a, false⟩ ∧
    run inspecting = ⟨false, 9, .b, false⟩ ∧
    run inspected = ⟨false, 0, .b, false⟩ := by
  decide

theorem towing_first : First clock [vanBlocked, tug] tug :=
  ⟨[vanBlocked], [], rfl, eligible_tug, fun y m e => by
    cases m with
    | head => exact absurd ((reason_ok _ _).mpr e) (by decide)
    | tail _ m => cases m⟩

theorem towing_holds : Holds towing tug :=
  (holds_cons _ _ _).mpr (.inl ⟨clock, _, rfl, free_opened, towing_first⟩)

theorem inspecting_holds : Holds inspecting van := by
  have free : Free towed := (run_represents _).free_iff.mp (by decide)
  exact (holds_cons _ _ _).mpr
    (.inl ⟨clock, _, rfl, free, ⟨[], [], rfl, eligible_van, nofun⟩⟩)

/-! ## Mutual exclusion -/

/-- While the tug holds the segment from end `a`, the van at end `b` is refused. -/
theorem opposite_refused :
    blocker (run towing) = .occupied ∧ decision (run towing) clock [van] = .none := by
  decide

theorem opposite_withheld (x : Request) : ¬ Grants towing clock [van] x :=
  fun g => g.1.2.2 tug towing_holds

/-! ## Closing while occupied -/

def closing : List Event := .close :: towing

def reopening : List Event := .reopen :: closing

theorem closed_held :
    run closing = ⟨true, 7, .a, false⟩ ∧ blocker (run closing) = .closed ∧
    run reopening = ⟨false, 7, .a, false⟩ ∧ blocker (run reopening) = .occupied ∧
    decision (run reopening) clock [van] = .none ∧
    run (.exit 7 .b :: reopening) = ⟨false, 0, .a, false⟩ := by
  decide

theorem closing_keeps : Holds reopening tug :=
  reopen_keeps.mpr (close_keeps.mpr towing_holds)

/-! ## Releases -/

/-- A repeated exit of the tug, after the van received the segment, leaves the van in place. -/
theorem old_release_kept :
    run (.exit 7 .b :: inspecting) = ⟨false, 9, .b, false⟩ := by
  decide

theorem old_release_holds : Holds (.exit 7 .b :: inspecting) van :=
  keeps inspecting_holds (by simp [Releases, van, tug, End.other])

/-- An exit of the tug past its own entry end releases nothing. -/
theorem wrong_end : run (.exit 7 .a :: towing) = ⟨false, 7, .a, false⟩ := by decide

/-- If the caller reuses the tug's identity for a new movement, the repeated exit of the earlier
movement frees the new one.  Identities that no two grants share exclude this. -/
theorem reused_identity :
    run (.propose clock [{ tug with asOf := 99 }] :: towed) = ⟨false, 7, .a, false⟩ ∧
    run (.exit 7 .b :: .propose clock [{ tug with asOf := 99 }] :: towed) =
      ⟨false, 0, .a, false⟩ := by
  decide

/-! ## Incursions -/

/-- A sighting withholds the segment, keeps the holder, and survives the holder's exit until the
segment is verified clear. -/
theorem incursion :
    blocker (run (.sight :: opened)) = .intruded ∧
    decision (run (.sight :: opened)) clock [tug] = .none ∧
    run (.sight :: towing) = ⟨false, 7, .a, true⟩ ∧
    blocker (run (.exit 7 .b :: .sight :: towing)) = .intruded ∧
    decision (run (.clear :: .exit 7 .b :: .sight :: towing)) clock [van] = van.choice := by
  decide

theorem incursion_withheld (x : Request) : ¬ Grants (.sight :: opened) clock [tug] x :=
  sighting_blocks (newer := []) nofun

/-! ## Omitted entries -/

/-- The selection is the first eligible entry of the supplied list: omitting the van promotes the
tug. -/
theorem omitted :
    decision (run opened) clock [van, tug] = van.choice ∧
    decision (run opened) clock [tug] = tug.choice := by
  decide

/-! ## Progress -/

/-- A third tug, which joins the list behind the van at time 1. -/
def tug₃ : Request := { tug with id := 13 }

/-- A fair run: the first tug, the van, the second tug, and the third tug receive the segment in
the supplied order, with times without events between. -/
def fairEvent (t : Nat) : Option Event :=
  if t = 0 then some (.propose clock [tug, van, tug₂])
  else if t = 2 then some (.exit 7 .b)
  else if t = 3 then some (.propose clock [van, tug₂, tug₃])
  else if t = 5 then some (.exit 9 .a)
  else if t = 6 then some (.propose clock [tug₂, tug₃])
  else if t = 7 then some (.exit 11 .b)
  else if t = 8 then some (.propose clock [tug₃])
  else if t = 9 then some (.exit 13 .b)
  else none

def fairQueue (t : Nat) : List Request :=
  if t = 0 then [tug, van, tug₂]
  else if t ≤ 3 then [van, tug₂, tug₃]
  else if t ≤ 6 then [tug₂, tug₃]
  else if t ≤ 8 then [tug₃]
  else []

def fair : Trace := ⟨⟨false, 0, .a, false⟩, fairEvent, fairQueue, fun _ => clock⟩

theorem fairEvent_late (t : Nat) (late : 10 ≤ t) : fairEvent t = none := by
  unfold fairEvent
  repeat rw [ite_eq_right (by omega)]

theorem fairQueue_late (t : Nat) (late : 9 ≤ t) : fairQueue t = [] := by
  unfold fairQueue
  repeat rw [ite_eq_right (by omega)]

theorem fair_late : ∀ k, fair.state (10 + k) = fair.state 10
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, Trace.state_succ, fair_late k]
    show advance _ (fairEvent (10 + k)) = _
    rw [fairEvent_late _ (Nat.le_add_right 10 k)]
    rfl

theorem fair_state (t : Nat) (late : 10 ≤ t) : fair.state t = ⟨false, 0, .a, false⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le late
  rw [fair_late k]
  decide

theorem fair_noClose (t : Nat) : fair.event t ≠ some .close := by
  show fairEvent t ≠ _
  by_cases late : 10 ≤ t
  · rw [fairEvent_late t late]
    nofun
  · have : ∀ t < 10, fairEvent t ≠ some .close := by decide
    exact this t (by omega)

theorem fair_noSight (t : Nat) : fair.event t ≠ some .sight := by
  show fairEvent t ≠ _
  by_cases late : 10 ≤ t
  · rw [fairEvent_late t late]
    nofun
  · have : ∀ t < 10, fairEvent t ≠ some .sight := by decide
    exact this t (by omega)

theorem fair_current (t : Nat) (c : Clock) (q : List Request)
    (ev : fair.event t = some (.propose c q)) : c = clock ∧ q = fairQueue t := by
  change fairEvent t = _ at ev
  by_cases late : 10 ≤ t
  · rw [fairEvent_late t late] at ev
    cases ev
  · have all : ∀ t < 10, (match fairEvent t with
        | some (.propose c q) => decide (c = clock ∧ q = fairQueue t)
        | _ => true) = true := by
      decide
    have := all t (by omega)
    rw [ev] at this
    exact of_decide_eq_true this

def releaseAt (t : Nat) : Nat :=
  if t ≤ 2 then 2 else if t ≤ 5 then 5 else if t ≤ 7 then 7 else 9

def proposeAt (t : Nat) : Nat :=
  if t = 0 then 0 else if t ≤ 3 then 3 else if t ≤ 6 then 6 else 8

theorem fair_releases (t : Nat) (held : (fair.state t).holder ≠ 0) :
    ∃ u ≥ t, fair.event u = some (.exit (fair.state t).holder (fair.state t).side.other) := by
  by_cases late : 10 ≤ t
  · exact absurd (by rw [fair_state _ late]) held
  · have all : ∀ t < 10, (fair.state t).holder ≠ 0 → t ≤ releaseAt t ∧
        fair.event (releaseAt t) =
          some (.exit (fair.state t).holder (fair.state t).side.other) := by
      decide +kernel
    obtain ⟨le, ev⟩ := all t (by omega) held
    exact ⟨releaseAt t, le, ev⟩

theorem fair_proposes (t : Nat) (free : (fair.state t).holder = 0)
    (waiting : ∃ x ∈ fairQueue t, Eligible clock x) :
    ∃ u ≥ t, ∃ c q, fair.event u = some (.propose c q) := by
  by_cases late : 9 ≤ t
  · obtain ⟨x, m, _⟩ := waiting
    rw [fairQueue_late t late] at m
    cases m
  · have all : ∀ t < 9, (fair.state t).holder = 0 → t ≤ proposeAt t ∧
        fair.event (proposeAt t) = some (.propose clock (fairQueue (proposeAt t))) := by
      decide +kernel
    obtain ⟨le, ev⟩ := all t (by omega) free
    exact ⟨proposeAt t, le, _, _, ev⟩

theorem fair_distinct (t : Nat) : ((fairQueue t).map (·.id)).Nodup := by
  unfold fairQueue
  repeat' split
  all_goals decide

theorem fair_segment (r : UInt64) : Segment fair r :=
  ⟨rfl, rfl, fun t _ => fair_noClose t, fun t _ => fair_noSight t,
    fun t c q _ ev => fair_current t c q ev⟩

theorem fair_fair (r : UInt64) : Fair fair r :=
  ⟨fun t _ held => fair_releases t held, fun t _ free waiting => fair_proposes t free waiting⟩

theorem fair_leaves (t : Nat) (free : (fair.state t).holder = 0)
    (taken : (fair.state (t + 1)).holder ≠ 0) :
    (fair.state (t + 1)).holder ∉ (fairQueue (t + 1)).map (·.id) := by
  by_cases late : 10 ≤ t
  · exact absurd (by rw [fair_state _ (by omega)]) taken
  · have all : ∀ t < 10, (fair.state t).holder = 0 ∧ (fair.state (t + 1)).holder ≠ 0 →
        (fair.state (t + 1)).holder ∉ (fairQueue (t + 1)).map (·.id) := by
      decide +kernel
    exact all t (by omega) ⟨free, taken⟩

/-- The list premises for a request served at time `s`, from checks of the times before `s`. -/
theorem fair_queue (r : UInt64) (s : Nat) (served : Served fair r s)
    (before : ∀ t < s, ∀ i ∈ ahead r (fairQueue (t + 1)), i ∈ ahead r (fairQueue t)) :
    Queue fair r where
  distinct t _ := fair_distinct t
  behind t w i m := by
    by_cases lt : t < s
    · exact before t lt i m
    · exact absurd w (Trace.not_waiting served (by omega))
  leaves t _ free taken := fair_leaves t free taken

/-- A request listed as `x` and eligible from time 0 up to its service at time `s` waits. -/
theorem fair_waits (r : UInt64) (s : Nat) (x : Request) (served : Served fair r s)
    (listed : ∀ t ≤ s, entry r (fairQueue t) = some x) (ok : reason clock x = .ok) :
    Waits fair r := by
  intro t w
  by_cases le : t ≤ s
  · exact ⟨x, listed t le, (reason_ok _ _).mp ok⟩
  · exact absurd w (Trace.not_waiting served (by omega))

/-- The van, which has two tugs behind it, one of which joins the list after it, receives the
segment by `served`. -/
theorem fair_van :
    ∃ t, Served fair 9 t ∧ ∃ x, entry 9 (fair.queue t) = some x ∧
      (fair.state (t + 1)).side = x.side :=
  have served : Served fair 9 3 := by
    unfold Served
    decide +kernel
  Trace.served (fair_segment 9) (fair_queue 9 3 served (by decide)) (fair_fair 9)
    (fair_waits 9 3 van served (by decide) (by decide))

/-- The first tug receives the segment by `served`. -/
theorem fair_tug :
    ∃ t, Served fair 7 t ∧ ∃ x, entry 7 (fair.queue t) = some x ∧
      (fair.state (t + 1)).side = x.side :=
  have served : Served fair 7 0 := by
    unfold Served
    decide +kernel
  Trace.served (fair_segment 7) (fair_queue 7 0 served (by decide)) (fair_fair 7)
    (fair_waits 7 0 tug served (by decide) (by decide))

/-- The second tug, behind the first tug and the van, receives the segment by `served`. -/
theorem fair_tug₂ :
    ∃ t, Served fair 11 t ∧ ∃ x, entry 11 (fair.queue t) = some x ∧
      (fair.state (t + 1)).side = x.side :=
  have served : Served fair 11 6 := by
    unfold Served
    decide +kernel
  Trace.served (fair_segment 11) (fair_queue 11 6 served (by decide)) (fair_fair 11)
    (fair_waits 11 6 tug₂ served (by decide) (by decide))

/-- The third tug joins the list at time 1 and receives the segment at time 8, by `served_after`
applied to the run from time 1. -/
theorem fair_tug₃ :
    ∃ t ≥ 1, Served fair 13 t ∧ ∃ x, entry 13 (fair.queue t) = some x ∧
      (fair.state (t + 1)).side = x.side := by
  have shift : ∀ t, (fair.after 1).state t = fair.state (1 + t) := Trace.after_state fair 1
  have served : Served (fair.after 1) 13 7 := by
    rw [Trace.served_after_iff]
    unfold Served
    decide +kernel
  have seg : Segment (fair.after 1) 13 :=
    ⟨show (fair.state 1).closed = false by decide, show (fair.state 1).intruded = false by decide,
      fun t _ => fair_noClose (1 + t),
      fun t _ => fair_noSight (1 + t), fun t c q _ ev => fair_current (1 + t) c q ev⟩
  have fairness : Fair (fair.after 1) 13 := by
    refine ⟨fun t _ held => ?_, fun t _ free waiting => ?_⟩
    · rw [shift] at held ⊢
      obtain ⟨u, le, ev⟩ := fair_releases (1 + t) held
      refine ⟨u - 1, by omega, ?_⟩
      show fair.event (1 + (u - 1)) = _
      rw [show 1 + (u - 1) = u by omega]
      exact ev
    · rw [shift] at free
      obtain ⟨u, le, c, q, ev⟩ := fair_proposes (1 + t) free waiting
      refine ⟨u - 1, by omega, c, q, ?_⟩
      show fair.event (1 + (u - 1)) = _
      rw [show 1 + (u - 1) = u by omega]
      exact ev
  have que : Queue (fair.after 1) 13 := by
    refine ⟨fun t _ => fair_distinct (1 + t), fun t w i m => ?_, fun t _ free taken => ?_⟩
    · by_cases lt : t < 7
      · have before : ∀ t < 7, ∀ i ∈ ahead 13 (fairQueue (1 + (t + 1))),
            i ∈ ahead 13 (fairQueue (1 + t)) := by
          decide
        exact before t lt i m
      · exact absurd w (Trace.not_waiting served (by omega))
    · rw [shift] at free taken ⊢
      exact fair_leaves (1 + t) free taken
  have waits : Waits (fair.after 1) 13 := by
    intro t w
    by_cases le : t ≤ 7
    · have listed : ∀ t ≤ 7, entry 13 (fairQueue (1 + t)) = some tug₃ := by decide
      have ok : Eligible clock tug₃ := (reason_ok _ _).mp (by decide)
      exact ⟨tug₃, listed t le, ok⟩
    · exact absurd w (Trace.not_waiting served (by omega))
  exact Trace.served_after 1 seg que fairness waits

/-- Both exits stay blocked, and the controller proposes at every time. -/
def stuck : Trace :=
  ⟨⟨false, 0, .a, false⟩, fun _ => some (.propose clock [tugBlocked, vanBlocked]),
    fun _ => [tugBlocked, vanBlocked], fun _ => clock⟩

theorem stuck_free : ∀ t, (stuck.state t).holder = 0
  | 0 => rfl
  | t + 1 => by
    rw [Trace.state_succ]
    show (admit (stuck.state t) (select clock [tugBlocked, vanBlocked])).holder = 0
    rcases (admit_cases (stuck.state t) (select clock [tugBlocked, vanBlocked])).2.2 with
      same | new
    · exact same.1.trans (stuck_free t)
    · rw [new.1]
      decide

/-- The run is fair, but no request is served: the eligibility premise fails for every identity,
the tug's and the van's included. -/
theorem stuck_fails (r : UInt64) :
    Segment stuck r ∧ Queue stuck r ∧ Fair stuck r ∧ (∀ t, ¬ Served stuck r t) ∧
      ¬ Waits stuck r := by
  have seg : Segment stuck r :=
    ⟨rfl, rfl, fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ _ ev => by cases ev; exact ⟨rfl, rfl⟩⟩
  have blocked : ∀ t, ∀ x ∈ stuck.queue t, x.id = r → x.exit ≠ .free := by
    intro t x m _
    change x ∈ [tugBlocked, vanBlocked] at m
    have : ∀ x ∈ [tugBlocked, vanBlocked], x.exit ≠ .free := by decide
    exact this x m
  have none : ∀ t, ¬ Served stuck r t := Trace.blocked_exit blocked
  have que : Queue stuck r :=
    ⟨fun _ _ => show ([tugBlocked, vanBlocked].map (·.id)).Nodup by decide, fun _ _ _ m => m,
      fun t _ _ taken => absurd (stuck_free (t + 1)) taken⟩
  have fairness : Fair stuck r :=
    ⟨fun t _ held => absurd (stuck_free t) held,
     fun t _ _ _ => ⟨t, Nat.le_refl t, _, _, rfl⟩⟩
  refine ⟨seg, que, fairness, none, fun waits => ?_⟩
  obtain ⟨t, s, _⟩ := Trace.served seg que fairness waits
  exact none t s

/-- The tug receives the segment, and its far end then stays blocked, so its verified exit never
occurs.  The controller proposes the van at every later time. -/
def held : Trace :=
  ⟨⟨false, 0, .a, false⟩,
    fun t => if t = 0 then some (.propose clock [tug, van]) else some (.propose clock [van]),
    fun t => if t = 0 then [tug, van] else [van], fun _ => clock⟩

/-- The van is never served after the tug's grant, and the release premise fails. -/
theorem held_fails : (∀ k, ¬ Served held 9 (1 + k)) ∧ ¬ Fair held 9 := by
  have one : (held.state 1).holder = 7 ∧ (held.state 1).side = .a := by decide
  have never : ∀ t ≥ 1,
      held.event t ≠ some (.exit (held.state 1).holder (held.state 1).side.other) := by
    intro t le
    show (if t = 0 then _ else _) ≠ _
    rw [ite_eq_right (by omega)]
    nofun
  have forever := Trace.held_forever (r := 9) 1 (by rw [one.1]; decide) never
  have notZero : ¬ Served held 9 0 := fun ⟨_, _, _, fv1⟩ =>
    absurd (one.1.symm.trans fv1) (by decide)
  refine ⟨fun k => (forever k).2.2, fun f => ?_⟩
  have w : Waiting held 9 1 := fun u lt => by
    obtain rfl : u = 0 := by omega
    exact notZero
  obtain ⟨u, le, ev⟩ := f.releases 1 w (by rw [one.1]; decide)
  exact never u le ev

/-- The tug ahead of the van at time `t`.  Its identity alternates between 100 and 101 from one
grant to the next, since a run with infinitely many grants repeats some word. -/
def front (t : Nat) : Request := { tug with id := if t / 2 % 2 = 0 then 100 else 101 }

/-- After each grant a new tug joins the list ahead of the van. -/
def starveQueue (t : Nat) : List Request := if t % 2 = 0 then [front t, van] else [van]

def starveEvent (t : Nat) : Option Event :=
  if t % 2 = 0 then some (.propose clock (starveQueue t)) else some (.exit (front t).id .b)

def starve : Trace := ⟨⟨false, 0, .a, false⟩, starveEvent, starveQueue, fun _ => clock⟩

theorem front_ok (t : Nat) : reason clock (front t) = .ok := by
  unfold front
  split <;> decide

theorem front_id (t : Nat) : (front t).id ≠ 0 ∧ (front t).id ≠ 9 := by
  unfold front
  split <;> decide

theorem starve_state : ∀ n, starve.state (2 * n) = ⟨false, 0, .a, false⟩ ∧
    starve.state (2 * n + 1) = ⟨false, (front (2 * n)).id, .a, false⟩
  | 0 => ⟨rfl, by decide⟩
  | n + 1 => by
    have odd := (starve_state n).2
    have even : starve.state (2 * (n + 1)) = ⟨false, 0, .a, false⟩ := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Trace.state_succ, odd]
      show advance _ (starveEvent (2 * n + 1)) = _
      unfold starveEvent
      rw [ite_eq_right (by omega)]
      show release _ (front (2 * n + 1)).id .b = _
      have same : front (2 * n + 1) = front (2 * n) := by
        unfold front
        rw [show (2 * n + 1) / 2 = 2 * n / 2 by omega]
      rw [same]
      unfold release
      rw [ite_eq_left ⟨rfl, rfl⟩]
    refine ⟨even, ?_⟩
    rw [Trace.state_succ, even]
    show advance _ (starveEvent (2 * (n + 1))) = _
    unfold starveEvent
    rw [ite_eq_left (by omega)]
    show admit _ (select clock (starveQueue (2 * (n + 1)))) = _
    unfold starveQueue
    rw [ite_eq_left (by omega), select_cons, ite_eq_left (front_ok _)]
    unfold admit
    rw [ite_eq_right (show (front (2 * (n + 1))).choice.id ≠ 0 from (front_id _).1),
      ite_eq_left (show blocker ⟨false, 0, .a, false⟩ = .ok from rfl)]
    rfl

theorem starve_at (t : Nat) :
    starve.state t = ⟨false, if t % 2 = 0 then 0 else (front t).id, .a, false⟩ := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, t = 2 * n ∨ t = 2 * n + 1 := ⟨t / 2, by omega⟩
  · rw [(starve_state n).1, ite_eq_left (by omega)]
  · rw [(starve_state n).2, ite_eq_right (by omega)]
    unfold front
    rw [show (2 * n + 1) / 2 = 2 * n / 2 by omega]

/-- Without the premise that no request joins the list ahead of it, the van starves: every other
premise of `served` holds, the van stays listed and eligible, and it is never served. -/
theorem starve_fails :
    Segment starve 9 ∧ Fair starve 9 ∧ Waits starve 9 ∧
    (∀ t, ((starve.queue t).map (·.id)).Nodup) ∧
    (∀ t, (starve.state t).holder = 0 → (starve.state (t + 1)).holder ≠ 0 →
      (starve.state (t + 1)).holder ∉ (starve.queue (t + 1)).map (·.id)) ∧
    (∀ t, ¬ Served starve 9 t) ∧ ¬ Queue starve 9 := by
  have holder : ∀ t, (starve.state t).holder = if t % 2 = 0 then 0 else (front t).id :=
    fun t => by rw [starve_at]
  have side : ∀ t, (starve.state t).side = .a := fun t => by rw [starve_at]
  have none : ∀ t, ¬ Served starve 9 t := fun t ⟨_, _, _, eq⟩ => by
    rw [holder] at eq
    split at eq
    · exact absurd eq.symm (by decide)
    · exact (front_id (t + 1)).2 eq
  refine ⟨⟨rfl, rfl, fun t _ => ?_, fun t _ => ?_, fun t c q _ ev => ?_⟩,
    ⟨fun t _ held => ?_, fun t _ free _ => ?_⟩, fun t _ => ?_, fun t => ?_,
    fun t free taken => ?_, none, fun que => ?_⟩
  · show starveEvent t ≠ _
    unfold starveEvent
    split <;> nofun
  · show starveEvent t ≠ _
    unfold starveEvent
    split <;> nofun
  · change starveEvent t = _ at ev
    unfold starveEvent at ev
    split at ev
    · cases ev
      exact ⟨rfl, rfl⟩
    · cases ev
  · rw [holder] at held
    by_cases even : t % 2 = 0
    · exact absurd (ite_eq_left even) held
    · refine ⟨t, Nat.le_refl t, ?_⟩
      show starveEvent t = _
      unfold starveEvent
      rw [ite_eq_right even, holder, ite_eq_right even, side]
      rfl
  · rw [holder] at free
    by_cases even : t % 2 = 0
    · refine ⟨t, Nat.le_refl t, clock, starveQueue t, ?_⟩
      show starveEvent t = _
      unfold starveEvent
      rw [ite_eq_left even]
    · rw [ite_eq_right even] at free
      exact absurd free (front_id t).1
  · refine ⟨van, ?_, eligible_van⟩
    show entry 9 (starveQueue t) = some van
    unfold starveQueue entry
    split
    · rw [List.find?_cons,
        show ((front t).id == 9) = false from beq_eq_false_iff_ne.mpr (front_id t).2]
      rfl
    · rfl
  · show ((starveQueue t).map (·.id)).Nodup
    unfold starveQueue
    split
    · exact List.nodup_cons.mpr ⟨by simp [(front_id t).2, van, tug], by simp⟩
    · simp
  · rw [holder] at free taken
    rw [holder]
    by_cases even : t % 2 = 0
    · rw [ite_eq_right (by omega)]
      show _ ∉ (starveQueue (t + 1)).map (·.id)
      unfold starveQueue
      rw [ite_eq_right (by omega)]
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      exact fun same => (front_id (t + 1)).2 (by rw [same]; rfl)
    · exact absurd free (by rw [ite_eq_right even]; exact (front_id t).1)
  · have := que.behind 1 (fun u _ => none u) 101
    revert this
    decide

end Demos.ATC.Lane.Cases
