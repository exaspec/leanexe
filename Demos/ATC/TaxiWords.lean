module

public import Demos.ATC.TaxiProof

@[expose] public section

namespace Demos.ATC.Taxi

open Routing

/-- The monitor without the content of the route in force, which the host keeps. -/
structure View where
  number : Nat
  taken : Nat
  present : Vertex
  crossed : Nat
  due : Option Key
  clock : Nat
  count : Nat
  status : Status
  deriving DecidableEq, Repr

def Monitor.view (m : Monitor) : View :=
  ⟨m.leg.number, m.taken, m.present, m.crossed, m.due, m.clock, m.count, m.status⟩

/-- The target and the crossing point of a step: what the host reports of the next step. -/
def Step.ahead (st : Step) : Vertex × Option Point := (st.target, st.crossing.map RunwayCrossing.point)

def View.expected (v : View) (ahead : Option (Vertex × Option Point)) : Option Segment :=
  ahead.map fun a => ⟨v.present, a.1, a.2⟩

def View.key (c : Config) (v : View) : Key := ⟨c.aircraft, v.number, v.crossed⟩

def View.observe (c : Config) (v : View) (ahead : Option (Vertex × Option Point)) (s : Sighting) :
    View :=
  match judge (v.expected ahead) (v.key c) v.due.isSome s.edge s.closed s.grant with
  | some r => { v with status := .deviated v.count r }
  | none =>
    if s.edge.crosses = none then
      { v with taken := v.taken + 1, present := s.edge.target, clock := s.time }
    else
      { v with taken := v.taken + 1, present := s.edge.target, crossed := v.crossed + 1,
               due := some (v.key c), clock := s.time }

def View.issued (v : View) (r : Revision) : Bool := r.authorized && decide (v.number < r.number)

def View.fits (v : View) (r : Revision) (valid : Bool) : Bool := decide (r.start = v.present) && valid

/-- `valid` is the validator's answer for the route of a revision record. -/
def View.advance (c : Config) (v : View) (ahead : Option (Vertex × Option Point)) (valid : Bool) :
    Record → View
  | .moved s =>
    match fault c v.clock s.aircraft s.time with
    | some y => { v with status := .unknown v.count y }
    | none =>
      if s.edge.source ≠ v.present then { v with status := .unknown v.count .discontinuity }
      else v.observe c ahead s
  | .revised r =>
    match fault c v.clock r.aircraft r.time with
    | some y => { v with status := .unknown v.count y }
    | none =>
      if v.issued r then
        if v.fits r valid then
          { v with number := r.number, taken := 0, crossed := 0, clock := r.time }
        else { v with status := .unknown v.count .unvalidated }
      else { v with clock := r.time }
  | .reported key time =>
    match fault c v.clock key.aircraft time with
    | some y => { v with status := .unknown v.count y }
    | none => { v with due := if v.due = some key then none else v.due, clock := time }
  | .gap _ _ => { v with status := .unknown v.count .gap }

def View.step (c : Config) (v : View) (ahead : Option (Vertex × Option Point)) (valid : Bool)
    (x : Record) : View :=
  match v.status with
  | .tracking => { v.advance c ahead valid x with count := v.count + 1 }
  | _ => { v with count := v.count + 1 }

/-- The validator's answer for the route of a revision record, and `false` for other records. -/
def validOf (c : Config) : Record → Bool
  | .revised r => (validate c.airport c.graph r.start r.steps r.goal).isSome
  | _ => false

theorem ahead_segment (v : Vertex) (o : Option Step) :
    (o.map Step.ahead).map (fun a => (⟨v, a.1, a.2⟩ : Segment)) = o.map (Step.segment v) := by
  cases o with
  | none => rfl
  | some st => cases st <;> rfl

/-- The source step seen without the route's content: the host's report of the next step and the
validator's answer determine it. -/
theorem step_view (c : Config) (m : Monitor) (x : Record) :
    (step c m x).view = m.view.step c (m.leg.steps[m.taken]?.map Step.ahead) (validOf c x) x := by
  obtain ⟨leg, taken, present, crossed, due, clock, count, status⟩ := m
  cases status with
  | deviated k r => rfl
  | unknown k y => rfl
  | tracking =>
    cases x with
    | moved s =>
      simp only [step, View.step, advance, View.advance, Monitor.view]
      cases fault c clock s.aircraft s.time with
      | some y => rfl
      | none =>
        by_cases hsrc : s.edge.source = present
        · simp only [hsrc, ne_eq, not_true_eq_false, ite_false, observe, View.observe,
            Monitor.expected, View.expected, Monitor.key, View.key, ahead_segment]
          generalize judge (leg.steps[taken]?.map (Step.segment present))
              ⟨c.aircraft, leg.number, crossed⟩ due.isSome s.edge s.closed s.grant = j
          cases j with
          | some r => rfl
          | none => by_cases hx : s.edge.crosses = none <;> simp only [hx, ite_true, ite_false]
        · simp only [hsrc, ne_eq, not_false_eq_true, ite_true]
    | revised r =>
      simp only [step, View.step, advance, View.advance, Monitor.view]
      cases fault c clock r.aircraft r.time with
      | some y => rfl
      | none =>
        have hi : issued ⟨leg, taken, present, crossed, due, clock, count, .tracking⟩ r =
            View.issued ⟨leg.number, taken, present, crossed, due, clock, count, .tracking⟩ r := rfl
        have hf : fits c ⟨leg, taken, present, crossed, due, clock, count, .tracking⟩ r =
            View.fits ⟨leg.number, taken, present, crossed, due, clock, count, .tracking⟩ r
              (validOf c (.revised r)) := rfl
        rw [hi, hf]
        by_cases h1 : View.issued ⟨leg.number, taken, present, crossed, due, clock, count,
            .tracking⟩ r = true <;>
          by_cases h2 : View.fits ⟨leg.number, taken, present, crossed, due, clock, count,
            .tracking⟩ r (validOf c (.revised r)) = true <;>
          simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] <;> rfl
    | reported k t =>
      simp only [step, View.step, advance, View.advance, Monitor.view]
      cases fault c clock k.aircraft t with
      | some y => rfl
      | none => rfl
    | gap => rfl

/-! ## Words -/

/-- The state in words: the number of the route in force, the steps and crossings taken, the
present vertex, the outstanding completion report as a flag with its revision and ordinal, the
time of the last record, the number of records, and the verdict with the position of the record
that set it. -/
structure Words where
  number : UInt64
  taken : UInt64
  present : UInt64
  crossed : UInt64
  due : UInt64
  dueRevision : UInt64
  dueOrdinal : UInt64
  clock : UInt64
  count : UInt64
  verdict : UInt64
  index : UInt64
  deriving DecidableEq, Repr

/-- One record in words.  `tag` 0 is a sighting, 1 a revision, 2 a completion report, and 3 a
gap.  `first` and `second` are the source and target vertices of a sighting, the number and start
of a revision, and the revision and ordinal of a report's key.  `flag` marks a crossing sighting
or an authorized revision.  `airport`, `strip`, and `point` give a crossing sighting's point.
`grant` is 0 for no grant, 1 for a reservation, and 2 for a crossing grant whose key is `holder`,
`revision`, and `ordinal` and whose point is `grantAirport`, `grantStrip`, and `grantPoint`. -/
structure Entry where
  tag : UInt64
  aircraft : UInt64
  time : UInt64
  first : UInt64
  second : UInt64
  flag : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  closed : UInt64
  grant : UInt64
  holder : UInt64
  revision : UInt64
  ordinal : UInt64
  grantAirport : UInt64
  grantStrip : UInt64
  grantPoint : UInt64
  source : UInt64
  deriving DecidableEq, Repr

/-- What the host supplies with each record: the aircraft, the next step of the route in force
(`kind` 0 for none, 1 for a taxi step, 2 for a crossing step, with its target and crossing point),
and the validator's answer for a revision's route (`valid`). -/
structure Lookup where
  aircraft : UInt64
  kind : UInt64
  target : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  valid : UInt64
  deriving DecidableEq, Repr

def top : UInt64 := 18446744073709551615

def Words.canonical (w : Words) : Bool :=
  decide ((w.verdict = 0 ∧ w.index = 0 ∨ 1 ≤ w.verdict ∧ w.verdict ≤ 13) ∧
    (w.due = 0 ∧ w.dueRevision = 0 ∧ w.dueOrdinal = 0 ∨ w.due = 1))

def Lookup.inRange (k : Lookup) : Bool := decide (k.kind ≤ 2 ∧ k.valid ≤ 1)

def Entry.wellFormed (e : Entry) : Bool :=
  decide (e.tag = 0 ∧ e.flag ≤ 1 ∧ e.closed ≤ 1 ∧ e.grant ≤ 2 ∨ e.tag = 1 ∧ e.flag ≤ 1 ∨
    e.tag = 2 ∨ e.tag = 3)

/-- The verdict of the first failed check of a sighting that starts at the present vertex, from 1
to 8 in the order of `Reason`, or 0 when the sighting continues the route. -/
def judgeWords (w : Words) (k : Lookup) (e : Entry) : UInt64 :=
  if k.kind = 0 then 1
  else if e.second = k.target then
    if e.flag = 0 then
      if k.kind = 2 then 3 else if e.closed = 1 then 6 else 0
    else if k.kind = 1 then 3
    else if e.airport = k.airport ∧ e.strip = k.strip then
      if e.point = k.point then
        if e.closed = 1 then 6
        else if w.due = 1 then 7
        else if e.grant = 2 ∧ e.holder = k.aircraft ∧ e.revision = w.number ∧
            e.ordinal = w.crossed ∧ e.grantAirport = k.airport ∧ e.grantStrip = k.strip ∧
            e.grantPoint = k.point then 0
        else 8
      else 5
    else 4
  else 2

def Words.fail (w : Words) (verdict : UInt64) : Words := { w with verdict := verdict, index := w.count }

def moveWords (w : Words) (k : Lookup) (e : Entry) : Words :=
  let r := judgeWords w k e
  if r = 0 then
    if e.flag = 0 then { w with taken := w.taken + 1, present := e.second, clock := e.time }
    else
      { w with taken := w.taken + 1, present := e.second, crossed := w.crossed + 1, due := 1,
               dueRevision := w.number, dueOrdinal := w.crossed, clock := e.time }
  else w.fail r

def reviseWords (w : Words) (k : Lookup) (e : Entry) : Words :=
  if e.flag = 1 ∧ w.number < e.first then
    if e.second = w.present ∧ k.valid = 1 then
      { w with number := e.first, taken := 0, crossed := 0, clock := e.time }
    else w.fail 13
  else { w with clock := e.time }

def reportWords (w : Words) (e : Entry) : Words :=
  if w.due = 1 ∧ w.dueRevision = e.first ∧ w.dueOrdinal = e.second then
    { w with due := 0, dueRevision := 0, dueOrdinal := 0, clock := e.time }
  else { w with clock := e.time }

/-- One well-formed record while tracking. -/
def advanceWords (w : Words) (k : Lookup) (e : Entry) : Words :=
  if e.tag = 3 then w.fail 9
  else if e.aircraft = k.aircraft then
    if e.time < w.clock then w.fail 11
    else if e.tag = 0 then
      if e.first = w.present then moveWords w k e else w.fail 12
    else if e.tag = 1 then reviseWords w k e
    else reportWords w e
  else w.fail 10

/-- One record.  The reply is 0 for a well-formed record, 1 for a malformed record, which counts
as a gap, 2 for noncanonical state or lookup words, and 3 when a counter is at the largest word.
Replies 2 and 3 return the state words unchanged. -/
def taxi (w : Words) (k : Lookup) (e : Entry) : Words × UInt64 :=
  if w.canonical && k.inRange then
    if w.count = top ∨ w.taken = top ∨ w.crossed = top then (w, 3)
    else
      let next :=
        if w.verdict = 0 then (if e.wellFormed then advanceWords w k e else w.fail 9) else w
      ({ next with count := w.count + 1 }, if e.wellFormed then 0 else 1)
  else (w, 2)

/-! ## Reading words -/

def Reason.code : Reason → UInt64
  | .beyond => 1 | .target => 2 | .label => 3 | .runway => 4 | .point => 5 | .closed => 6
  | .reportDue => 7 | .grant => 8

def Cause.code : Cause → UInt64
  | .gap => 9 | .aircraft => 10 | .order => 11 | .discontinuity => 12 | .unvalidated => 13

def Status.verdict : Status → UInt64
  | .tracking => 0
  | .deviated _ r => r.code
  | .unknown _ y => y.code

def Status.index : Status → Nat
  | .tracking => 0
  | .deviated k _ => k
  | .unknown k _ => k

def statusOf (verdict index : UInt64) : Status :=
  if verdict = 1 then .deviated index.toNat .beyond
  else if verdict = 2 then .deviated index.toNat .target
  else if verdict = 3 then .deviated index.toNat .label
  else if verdict = 4 then .deviated index.toNat .runway
  else if verdict = 5 then .deviated index.toNat .point
  else if verdict = 6 then .deviated index.toNat .closed
  else if verdict = 7 then .deviated index.toNat .reportDue
  else if verdict = 8 then .deviated index.toNat .grant
  else if verdict = 9 then .unknown index.toNat .gap
  else if verdict = 10 then .unknown index.toNat .aircraft
  else if verdict = 11 then .unknown index.toNat .order
  else if verdict = 12 then .unknown index.toNat .discontinuity
  else if verdict = 13 then .unknown index.toNat .unvalidated
  else .tracking

/-- The view that words denote for the configuration's aircraft. -/
def Words.view (c : Config) (w : Words) : View :=
  ⟨w.number.toNat, w.taken.toNat, ⟨w.present.toNat⟩, w.crossed.toNat,
    if w.due = 1 then some ⟨c.aircraft, w.dueRevision.toNat, w.dueOrdinal.toNat⟩ else none,
    w.clock.toNat, w.count.toNat, statusOf w.verdict w.index⟩

def Lookup.ahead (k : Lookup) : Option (Vertex × Option Point) :=
  if k.kind = 0 then none
  else some (⟨k.target.toNat⟩,
    if k.kind = 2 then some ⟨⟨⟨k.airport.toNat⟩, ⟨k.strip.toNat⟩⟩, ⟨k.point.toNat⟩⟩ else none)

def Entry.label (e : Entry) : Option Point :=
  if e.flag = 1 then some ⟨⟨⟨e.airport.toNat⟩, ⟨e.strip.toNat⟩⟩, ⟨e.point.toNat⟩⟩ else none

def Entry.grantOf (e : Entry) : Grant :=
  if e.grant = 1 then
    .reservation ⟨⟨⟨e.grantAirport.toNat⟩, ⟨e.grantStrip.toNat⟩⟩, ⟨e.holder.toNat⟩, ⟨e.ordinal.toNat⟩⟩
  else if e.grant = 2 then
    .crossing ⟨⟨e.holder.toNat⟩, e.revision.toNat, e.ordinal.toNat⟩
      ⟨⟨⟨e.grantAirport.toNat⟩, ⟨e.grantStrip.toNat⟩⟩, ⟨e.grantPoint.toNat⟩⟩
  else .vacant

/-- The record that words denote.  The host binds each revision number to one route, `routes`,
whose steps and goal a revision record takes.  A malformed record denotes a gap. -/
def Entry.decode (routes : Nat → List Step × Vertex) (e : Entry) : Record :=
  if e.wellFormed then
    if e.tag = 0 then
      .moved ⟨⟨e.aircraft.toNat⟩, ⟨⟨e.first.toNat⟩, ⟨e.second.toNat⟩, e.label⟩, decide (e.closed = 1),
        e.grantOf, ⟨e.source.toNat⟩, e.time.toNat⟩
    else if e.tag = 1 then
      .revised ⟨⟨e.aircraft.toNat⟩, e.first.toNat, ⟨e.second.toNat⟩, (routes e.first.toNat).1,
        (routes e.first.toNat).2, decide (e.flag = 1), e.time.toNat⟩
    else if e.tag = 2 then
      .reported ⟨⟨e.aircraft.toNat⟩, e.first.toNat, e.second.toNat⟩ e.time.toNat
    else .gap ⟨e.source.toNat⟩ e.time.toNat
  else .gap ⟨e.source.toNat⟩ e.time.toNat

/-! ## Agreement of the words with the view -/

theorem toNat_succ {a : UInt64} (h : a ≠ top) : (a + 1).toNat = a.toNat + 1 := by
  have : a.toNat < 18446744073709551615 := by
    have hlt := UInt64.toNat_lt a
    have hne : a.toNat ≠ 18446744073709551615 := fun e => h (UInt64.toNat_inj.mp (by simpa [top] using e))
    simp at hlt
    omega
  rw [UInt64.toNat_add]
  simp
  omega

theorem eq_toNat {a b : UInt64} : a.toNat = b.toNat ↔ a = b := UInt64.toNat_inj

theorem vertex_eq {a b : UInt64} : (⟨a.toNat⟩ : Vertex) = ⟨b.toNat⟩ ↔ a = b := by
  simp [UInt64.toNat_inj]

theorem statusOf_zero (i : UInt64) : statusOf 0 i = .tracking := rfl

theorem statusOf_reason (r : Reason) (i : UInt64) : statusOf r.code i = .deviated i.toNat r := by
  cases r <;> rfl

theorem statusOf_cause (y : Cause) (i : UInt64) : statusOf y.code i = .unknown i.toNat y := by
  cases y <;> rfl

theorem statusOf_ne {v i : UInt64} (lo : 1 ≤ v) (hi : v ≤ 13) : statusOf v i ≠ .tracking := by
  have : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨
      v = 11 ∨ v = 12 ∨ v = 13 := by
    rw [UInt64.le_iff_toNat_le] at lo hi
    simp only [← UInt64.toNat_inj] at *
    simp at lo hi ⊢
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [statusOf]

theorem canonical_iff (w : Words) :
    w.canonical = true ↔ (w.verdict = 0 ∧ w.index = 0 ∨ 1 ≤ w.verdict ∧ w.verdict ≤ 13) ∧
      (w.due = 0 ∧ w.dueRevision = 0 ∧ w.dueOrdinal = 0 ∨ w.due = 1) := by
  simp [Words.canonical]

theorem tracking_iff {c : Config} {w : Words} (h : w.canonical = true) :
    (w.view c).status = .tracking ↔ w.verdict = 0 := by
  rcases ((canonical_iff w).mp h).1 with ⟨h0, -⟩ | ⟨lo, hi⟩
  · simp [Words.view, h0, statusOf_zero]
  · refine ⟨fun hs => absurd hs (statusOf_ne lo hi), fun h0 => ?_⟩
    rw [h0] at lo
    exact absurd lo (by decide)

theorem view_fail (c : Config) (w : Words) (v : UInt64) :
    (w.fail v).view c = { w.view c with status := statusOf v w.count } := rfl

theorem view_count (c : Config) (w next : Words) (h : w.count ≠ top) :
    ({ next with count := w.count + 1 }).view c = { next.view c with count := w.count.toNat + 1 } := by
  simp [Words.view, toNat_succ h]

def codeOf : Option Reason → UInt64
  | none => 0
  | some r => r.code

theorem two_cases {x : UInt64} (h : x ≤ 1) : x = 0 ∨ x = 1 := by
  rw [UInt64.le_iff_toNat_le] at h
  simp only [← UInt64.toNat_inj] at *
  simp at h ⊢
  omega

theorem three_cases {x : UInt64} (h : x ≤ 2) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rw [UInt64.le_iff_toNat_le] at h
  simp only [← UInt64.toNat_inj] at *
  simp at h ⊢
  omega

theorem grantOf_crossing {e : Entry} (hg : e.grant ≤ 2) {a n o x y z : UInt64} :
    e.grantOf = .crossing ⟨⟨a.toNat⟩, n.toNat, o.toNat⟩ ⟨⟨⟨x.toNat⟩, ⟨y.toNat⟩⟩, ⟨z.toNat⟩⟩ ↔
      e.grant = 2 ∧ e.holder = a ∧ e.revision = n ∧ e.ordinal = o ∧ e.grantAirport = x ∧
        e.grantStrip = y ∧ e.grantPoint = z := by
  rcases three_cases hg with h | h | h <;> simp [Entry.grantOf, h, UInt64.toNat_inj, and_assoc]

theorem judgeWords_eq {c : Config} {w : Words} {k : Lookup} {e : Entry}
    (hw : w.canonical = true) (hk : k.inRange = true) (ha : c.aircraft = ⟨k.aircraft.toNat⟩)
    (hf : e.flag ≤ 1) (hc : e.closed ≤ 1) (hg : e.grant ≤ 2) :
    judgeWords w k e = codeOf (judge ((w.view c).expected k.ahead) ((w.view c).key c)
      (w.view c).due.isSome ⟨⟨e.first.toNat⟩, ⟨e.second.toNat⟩, e.label⟩ (decide (e.closed = 1))
      e.grantOf) := by
  have hkind : k.kind = 0 ∨ k.kind = 1 ∨ k.kind = 2 := three_cases (by simp [Lookup.inRange] at hk; exact hk.1)
  have hdue : w.due = 0 ∨ w.due = 1 := by
    rcases ((canonical_iff w).mp hw).2 with ⟨h, -⟩ | h <;> simp [h]
  have hkey : (w.view c).key c = ⟨⟨k.aircraft.toNat⟩, w.number.toNat, w.crossed.toNat⟩ := by
    simp [View.key, Words.view, ha]
  rw [hkey]
  rcases hkind with hk0 | hk1 | hk2
  · simp [judgeWords, hk0, Lookup.ahead, View.expected, judge, codeOf, Reason.code]
  · have hah : k.ahead = some (⟨k.target.toNat⟩, none) := by simp [Lookup.ahead, hk1]
    rw [hah]
    rcases two_cases hf with hfv | hfv <;> rcases two_cases hc with hcv | hcv <;>
      by_cases ht : e.second = k.target <;>
      simp [judgeWords, hk1, hfv, hcv, ht, View.expected, judge, codeOf, Reason.code,
        Entry.label, UInt64.toNat_inj]
  · have hah : k.ahead = some (⟨k.target.toNat⟩,
        some ⟨⟨⟨k.airport.toNat⟩, ⟨k.strip.toNat⟩⟩, ⟨k.point.toNat⟩⟩) := by
      simp [Lookup.ahead, hk2]
    rw [hah]
    have hdue' : (w.view c).due.isSome = decide (w.due = 1) := by
      by_cases h1 : w.due = 1 <;> simp [Words.view, h1]
    rw [hdue']
    by_cases ht : e.second = k.target
    · rcases two_cases hf with hfv | hfv
      · simp [judgeWords, hk2, hfv, ht, View.expected, judge, codeOf, Reason.code, Entry.label]
      · have hlab : e.label = some ⟨⟨⟨e.airport.toNat⟩, ⟨e.strip.toNat⟩⟩, ⟨e.point.toNat⟩⟩ := by
          simp [Entry.label, hfv]
        rw [hlab]
        have hne : e.flag ≠ 0 := by rw [hfv]; decide
        by_cases hr : e.airport = k.airport ∧ e.strip = k.strip
        · by_cases hp : e.point = k.point
          · rcases two_cases hc with hcv | hcv
            · rcases hdue with hd | hd
              · by_cases hgr : e.grant = 2 ∧ e.holder = k.aircraft ∧ e.revision = w.number ∧
                    e.ordinal = w.crossed ∧ e.grantAirport = k.airport ∧
                    e.grantStrip = k.strip ∧ e.grantPoint = k.point
                · have := (grantOf_crossing hg (a := k.aircraft) (n := w.number) (o := w.crossed)
                    (x := k.airport) (y := k.strip) (z := k.point)).mpr hgr
                  simp [judgeWords, hk2, hne, ht, hr, hp, hcv, hd, hgr, View.expected, judge,
                    codeOf, this]
                · have := mt (grantOf_crossing hg (a := k.aircraft) (n := w.number)
                    (o := w.crossed) (x := k.airport) (y := k.strip) (z := k.point)).mp hgr
                  simp only [judgeWords, hk2, hne, ht, hr, hp, hcv, hd, View.expected, judge,
                    codeOf]
                  simp [hgr, this, Reason.code]
              · simp [judgeWords, hk2, hne, ht, hr, hp, hcv, hd, View.expected, judge, codeOf,
                  Reason.code]
            · simp [judgeWords, hk2, hne, ht, hr, hp, hcv, View.expected, judge, codeOf,
                Reason.code]
          · simp [judgeWords, hk2, hne, ht, hr, hp, View.expected, judge, codeOf, Reason.code,
              UInt64.toNat_inj]
        · have hr' : ¬ (e.airport.toNat = k.airport.toNat ∧ e.strip.toNat = k.strip.toNat) := by
            simpa [UInt64.toNat_inj] using hr
          simp only [judgeWords, hk2, hne, ht, hr, View.expected, judge, codeOf]
          simp [hr', Reason.code]
    · simp [judgeWords, hk2, ht, View.expected, judge, codeOf, Reason.code, UInt64.toNat_inj]

theorem codeOf_eq_zero {j : Option Reason} : codeOf j = 0 ↔ j = none := by
  cases j with
  | none => simp [codeOf]
  | some r => cases r <;> simp [codeOf, Reason.code]

theorem wellFormed_iff (e : Entry) :
    e.wellFormed = true ↔ e.tag = 0 ∧ e.flag ≤ 1 ∧ e.closed ≤ 1 ∧ e.grant ≤ 2 ∨
      e.tag = 1 ∧ e.flag ≤ 1 ∨ e.tag = 2 ∨ e.tag = 3 := by
  simp [Entry.wellFormed]

theorem fault_words {c : Config} {k : Lookup} (ha : c.aircraft = ⟨k.aircraft.toNat⟩)
    (clock a time : UInt64) :
    fault c clock.toNat ⟨a.toNat⟩ time.toNat =
      if a = k.aircraft then (if time < clock then some .order else none) else some .aircraft := by
  have hlt : time.toNat < clock.toNat ↔ time < clock := UInt64.lt_iff_toNat_lt.symm
  by_cases h1 : a = k.aircraft <;> by_cases h2 : time < clock <;>
    simp [fault, ha, h1, h2, UInt64.toNat_inj, hlt]

theorem move_view {c : Config} {w : Words} {k : Lookup} {e : Entry}
    (hw : w.canonical = true) (hk : k.inRange = true) (ha : c.aircraft = ⟨k.aircraft.toNat⟩)
    (hf : e.flag ≤ 1) (hc : e.closed ≤ 1) (hg : e.grant ≤ 2) (ht : w.taken ≠ top)
    (hx : w.crossed ≠ top) (s : Sighting)
    (hs : s = ⟨⟨e.aircraft.toNat⟩, ⟨⟨e.first.toNat⟩, ⟨e.second.toNat⟩, e.label⟩,
      decide (e.closed = 1), e.grantOf, ⟨e.source.toNat⟩, e.time.toNat⟩) :
    (moveWords w k e).view c = (w.view c).observe c k.ahead s := by
  subst hs
  have hj := judgeWords_eq (c := c) hw hk ha hf hc hg
  unfold moveWords View.observe
  simp only
  generalize hJ : judge ((w.view c).expected k.ahead) ((w.view c).key c) (w.view c).due.isSome
    ⟨⟨e.first.toNat⟩, ⟨e.second.toNat⟩, e.label⟩ (decide (e.closed = 1)) e.grantOf = J at hj
  cases J with
  | some r =>
    have hne : judgeWords w k e ≠ 0 := by
      rw [hj]; cases r <;> simp [codeOf, Reason.code]
    rw [ite_eq_right hne, view_fail, hj]
    simp [codeOf, statusOf_reason, Words.view]
  | none =>
    rw [hj]
    simp only [codeOf, ite_true]
    rcases two_cases hf with hfv | hfv
    · have hl : e.label = none := by simp [Entry.label, hfv]
      simp [hfv, hl, Words.view, toNat_succ ht]
    · have hl : e.label ≠ none := by simp [Entry.label, hfv]
      have hne : e.flag ≠ 0 := by rw [hfv]; decide
      simp [hne, hl, Words.view, toNat_succ ht, toNat_succ hx, View.key]

theorem advance_view {c : Config} {routes : Nat → List Step × Vertex} {w : Words} {k : Lookup}
    {e : Entry} (hw : w.canonical = true) (hk : k.inRange = true)
    (ha : c.aircraft = ⟨k.aircraft.toNat⟩) (hwf : e.wellFormed = true) (ht : w.taken ≠ top)
    (hx : w.crossed ≠ top) :
    (advanceWords w k e).view c =
      (w.view c).advance c k.ahead (decide (k.valid = 1)) (e.decode routes) := by
  have hclock : (w.view c).clock = w.clock.toNat := rfl
  rcases (wellFormed_iff e).mp hwf with ⟨h0, hf, hc, hg⟩ | ⟨h1, hf⟩ | h2 | h3
  · have hd : e.decode routes = .moved ⟨⟨e.aircraft.toNat⟩, ⟨⟨e.first.toNat⟩, ⟨e.second.toNat⟩,
        e.label⟩, decide (e.closed = 1), e.grantOf, ⟨e.source.toNat⟩, e.time.toNat⟩ := by
      simp [Entry.decode, hwf, h0]
    rw [hd]
    simp only [View.advance, hclock, fault_words ha]
    have hne3 : e.tag ≠ 3 := by rw [h0]; decide
    unfold advanceWords
    rw [ite_eq_right hne3]
    by_cases hac : e.aircraft = k.aircraft
    · rw [ite_eq_left hac, ite_eq_left hac]
      by_cases hti : e.time < w.clock
      · rw [ite_eq_left hti, ite_eq_left hti, view_fail]
        rfl
      · rw [ite_eq_right hti, ite_eq_right hti, ite_eq_left h0]
        simp only
        by_cases hsrc : e.first = w.present
        · have hv : ¬ ((⟨e.first.toNat⟩ : Vertex) ≠ (w.view c).present) := by
            simp [Words.view, hsrc]
          rw [ite_eq_left hsrc, ite_eq_right hv]
          exact move_view hw hk ha hf hc hg ht hx _ rfl
        · have hv : ((⟨e.first.toNat⟩ : Vertex) ≠ (w.view c).present) := by
            simp [Words.view, UInt64.toNat_inj, hsrc]
          rw [ite_eq_right hsrc, ite_eq_left hv, view_fail]
          rfl
    · rw [ite_eq_right hac, ite_eq_right hac, view_fail]
      rfl
  · have h0 : e.tag ≠ 0 := by rw [h1]; decide
    have h3 : e.tag ≠ 3 := by rw [h1]; decide
    have hd : e.decode routes = .revised ⟨⟨e.aircraft.toNat⟩, e.first.toNat, ⟨e.second.toNat⟩,
        (routes e.first.toNat).1, (routes e.first.toNat).2, decide (e.flag = 1), e.time.toNat⟩ := by
      simp [Entry.decode, hwf, h1]
    rw [hd]
    simp only [View.advance, hclock, fault_words ha]
    unfold advanceWords
    rw [ite_eq_right h3]
    by_cases hac : e.aircraft = k.aircraft
    · rw [ite_eq_left hac, ite_eq_left hac]
      by_cases hti : e.time < w.clock
      · rw [ite_eq_left hti, ite_eq_left hti, view_fail]
        rfl
      · rw [ite_eq_right hti, ite_eq_right hti, ite_eq_right h0, ite_eq_left h1]
        simp only
        unfold reviseWords
        by_cases hi : e.flag = 1 ∧ w.number < e.first
        · have hi' : (w.view c).issued ⟨⟨e.aircraft.toNat⟩, e.first.toNat, ⟨e.second.toNat⟩,
              (routes e.first.toNat).1, (routes e.first.toNat).2, decide (e.flag = 1),
              e.time.toNat⟩ = true := by
            simp [View.issued, Words.view, hi.1, UInt64.lt_iff_toNat_lt.mp hi.2]
          rw [ite_eq_left hi, ite_eq_left hi']
          by_cases hy : e.second = w.present ∧ k.valid = 1
          · have hy' : (w.view c).fits ⟨⟨e.aircraft.toNat⟩, e.first.toNat, ⟨e.second.toNat⟩,
                (routes e.first.toNat).1, (routes e.first.toNat).2, decide (e.flag = 1),
                e.time.toNat⟩ (decide (k.valid = 1)) = true := by
              simp [View.fits, Words.view, hy.1, hy.2]
            rw [ite_eq_left hy, ite_eq_left hy']
            rfl
          · have hy' : ¬ (w.view c).fits ⟨⟨e.aircraft.toNat⟩, e.first.toNat, ⟨e.second.toNat⟩,
                (routes e.first.toNat).1, (routes e.first.toNat).2, decide (e.flag = 1),
                e.time.toNat⟩ (decide (k.valid = 1)) = true := by
              simpa [View.fits, Words.view, UInt64.toNat_inj] using hy
            rw [ite_eq_right hy, ite_eq_right hy', view_fail]
            rfl
        · have hi' : ¬ (w.view c).issued ⟨⟨e.aircraft.toNat⟩, e.first.toNat, ⟨e.second.toNat⟩,
              (routes e.first.toNat).1, (routes e.first.toNat).2, decide (e.flag = 1),
              e.time.toNat⟩ = true := by
            intro h
            apply hi
            simp only [View.issued, Words.view, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.1, UInt64.lt_iff_toNat_lt.mpr (of_decide_eq_true h.2)⟩
          rw [ite_eq_right hi, ite_eq_right hi']
          rfl
    · rw [ite_eq_right hac, ite_eq_right hac, view_fail]
      rfl
  · have h0 : e.tag ≠ 0 := by rw [h2]; decide
    have h1 : e.tag ≠ 1 := by rw [h2]; decide
    have h3 : e.tag ≠ 3 := by rw [h2]; decide
    have hd : e.decode routes =
        .reported ⟨⟨e.aircraft.toNat⟩, e.first.toNat, e.second.toNat⟩ e.time.toNat := by
      simp [Entry.decode, hwf, h2]
    rw [hd]
    simp only [View.advance, hclock, fault_words ha]
    unfold advanceWords
    rw [ite_eq_right h3]
    by_cases hac : e.aircraft = k.aircraft
    · rw [ite_eq_left hac, ite_eq_left hac]
      by_cases hti : e.time < w.clock
      · rw [ite_eq_left hti, ite_eq_left hti, view_fail]
        rfl
      · rw [ite_eq_right hti, ite_eq_right hti, ite_eq_right h0, ite_eq_right h1]
        simp only
        unfold reportWords
        have hkey : (⟨⟨e.aircraft.toNat⟩, e.first.toNat, e.second.toNat⟩ : Key) =
            ⟨c.aircraft, e.first.toNat, e.second.toNat⟩ := by rw [ha, hac]
        rw [hkey]
        by_cases hr : w.due = 1 ∧ w.dueRevision = e.first ∧ w.dueOrdinal = e.second
        · rw [ite_eq_left hr]
          simp [Words.view, hr.1, hr.2.1, hr.2.2]
        · rw [ite_eq_right hr]
          by_cases hd1 : w.due = 1
          · have : ¬ (w.dueRevision = e.first ∧ w.dueOrdinal = e.second) := fun h => hr ⟨hd1, h⟩
            simp [Words.view, hd1, UInt64.toNat_inj] at this ⊢
            exact this
          · simp [Words.view, hd1]
    · rw [ite_eq_right hac, ite_eq_right hac, view_fail]
      rfl
  · have hd : e.decode routes = .gap ⟨e.source.toNat⟩ e.time.toNat := by
      have : e.tag ≠ 0 := by rw [h3]; decide
      have : e.tag ≠ 1 := by rw [h3]; decide
      have : e.tag ≠ 2 := by rw [h3]; decide
      simp [Entry.decode, *]
    rw [hd]
    unfold advanceWords
    rw [ite_eq_left h3, view_fail]
    rfl

theorem judgeWords_le (w : Words) (k : Lookup) (e : Entry) : judgeWords w k e ≤ 8 := by
  unfold judgeWords
  repeat' split
  all_goals decide

theorem canonical_fail {w : Words} {r : UInt64} (hw : w.canonical = true) (h1 : 1 ≤ r)
    (h2 : r ≤ 13) : (w.fail r).canonical = true := by
  rw [canonical_iff] at *
  exact ⟨.inr ⟨h1, h2⟩, hw.2⟩

theorem canonical_keep {w w' : Words} (hw : w.canonical = true) (hv : w'.verdict = w.verdict)
    (hi : w'.index = w.index) (hd : w'.due = w.due) (hr : w'.dueRevision = w.dueRevision)
    (ho : w'.dueOrdinal = w.dueOrdinal) : w'.canonical = true := by
  rw [canonical_iff] at *
  rw [hv, hi, hd, hr, ho]
  exact hw

theorem canonical_advance {w : Words} {k : Lookup} {e : Entry} (hw : w.canonical = true) :
    (advanceWords w k e).canonical = true := by
  have f (r : UInt64) (h1 : 1 ≤ r) (h2 : r ≤ 13) := canonical_fail hw h1 h2
  unfold advanceWords
  split
  · exact f 9 (by decide) (by decide)
  split
  · split
    · exact f 11 (by decide) (by decide)
    split
    · split
      · unfold moveWords
        simp only
        split
        · split
          · exact canonical_keep hw rfl rfl rfl rfl rfl
          · rw [canonical_iff] at hw ⊢
            exact ⟨hw.1, .inr rfl⟩
        · next hr =>
          refine f _ ?_ (UInt64.le_trans (judgeWords_le w k e) (by decide))
          rw [UInt64.le_iff_toNat_le]
          have : (judgeWords w k e).toNat ≠ 0 := fun h => hr (UInt64.toNat_inj.mp (by simpa using h))
          simp
          omega
      · exact f 12 (by decide) (by decide)
    split
    · unfold reviseWords
      split
      · split
        · exact canonical_keep hw rfl rfl rfl rfl rfl
        · exact f 13 (by decide) (by decide)
      · exact canonical_keep hw rfl rfl rfl rfl rfl
    · unfold reportWords
      split
      · rw [canonical_iff] at hw ⊢
        exact ⟨hw.1, .inl ⟨rfl, rfl, rfl⟩⟩
      · exact canonical_keep hw rfl rfl rfl rfl rfl
  · exact f 10 (by decide) (by decide)

/-- The state words of every call that starts from canonical words are canonical. -/
theorem canonical_taxi {w : Words} (hw : w.canonical = true) (k : Lookup) (e : Entry) :
    (taxi w k e).1.canonical = true := by
  unfold taxi
  split
  · split
    · exact hw
    · simp only
      apply canonical_keep (w := if w.verdict = 0 then
          (if e.wellFormed then advanceWords w k e else w.fail 9) else w) _ rfl rfl rfl rfl rfl
      split
      · split
        · exact canonical_advance hw
        · exact canonical_fail hw (by decide) (by decide)
      · exact hw
  · exact hw

/-- For canonical words with no counter at the largest word, the call computes the view step on
the record that the entry denotes, and replies 0 for a well-formed entry and 1 otherwise. -/
theorem taxi_view {c : Config} {routes : Nat → List Step × Vertex} {w : Words} {k : Lookup}
    {e : Entry} (hw : w.canonical = true) (hk : k.inRange = true)
    (ha : c.aircraft = ⟨k.aircraft.toNat⟩) (hn : w.count ≠ top) (ht : w.taken ≠ top)
    (hx : w.crossed ≠ top) :
    (taxi w k e).1.view c = (w.view c).step c k.ahead (decide (k.valid = 1)) (e.decode routes) ∧
      (taxi w k e).2 = if e.wellFormed then 0 else 1 := by
  have hok : (w.canonical && k.inRange) = true := by simp [hw, hk]
  have hno : ¬ (w.count = top ∨ w.taken = top ∨ w.crossed = top) := by
    rintro (h | h | h) <;> contradiction
  unfold taxi
  rw [ite_eq_left hok, ite_eq_right hno]
  refine ⟨?_, rfl⟩
  simp only
  rw [view_count c w _ hn]
  by_cases hv : w.verdict = 0
  · have hs : (w.view c).status = .tracking := (tracking_iff hw).mpr hv
    rw [ite_eq_left hv]
    unfold View.step
    rw [hs]
    simp only
    by_cases hwf : e.wellFormed = true
    · rw [ite_eq_left hwf, advance_view hw hk ha hwf ht hx]
      rfl
    · have hd : e.decode routes = .gap ⟨e.source.toNat⟩ e.time.toNat := by
        simp [Entry.decode, hwf]
      rw [ite_eq_right hwf, hd, view_fail]
      rfl
  · have hs : (w.view c).status ≠ .tracking := fun h => hv ((tracking_iff hw).mp h)
    rw [ite_eq_right hv]
    unfold View.step
    split
    · next h => exact absurd h hs
    · rfl

/-! ## Runs over histories -/

/-- What a faithful host supplies with the record `x` after the monitor `m`: words in range, the
aircraft of the configuration, the next step of the route in force, and, for a revision, the
validator's answer for its route. -/
structure Faithful (c : Config) (m : Monitor) (k : Lookup) (x : Record) : Prop where
  range : k.inRange = true
  aircraft : c.aircraft = ⟨k.aircraft.toNat⟩
  ahead : k.ahead = m.leg.steps[m.taken]?.map Step.ahead
  valid : ∀ r, x = .revised r → decide (k.valid = 1) = validOf c x

theorem View.step_valid {c : Config} {v : View} {a : Option (Vertex × Option Point)} {b b' : Bool}
    {x : Record} (h : ∀ r, x = .revised r → b = b') : v.step c a b x = v.step c a b' x := by
  cases x with
  | revised r => rw [h r rfl]
  | _ => rfl

/-- The counters of a run: one count per record, at most as many steps as records, and at most as
many crossings as steps. -/
theorem run_counts (c : Config) (rs : List Record) :
    (run c rs).count = rs.length ∧ (run c rs).taken ≤ (run c rs).count ∧
      (run c rs).crossed ≤ (run c rs).taken := by
  induction rs using snoc_induction with
  | nil => exact ⟨rfl, Nat.le_refl 0, Nat.le_refl 0⟩
  | snoc xs x ih =>
    rw [run_append, List.length_append, List.length_singleton]
    obtain ⟨hc, ht, hx⟩ := ih
    rw [← hc]
    generalize run c xs = m at ht hx
    unfold step
    split
    · cases x with
      | moved s =>
        simp only [advance]
        cases fault c m.clock s.aircraft s.time with
        | some y => exact ⟨by simp, by simp; omega, hx⟩
        | none =>
          simp only
          split
          · exact ⟨by simp, by simp; omega, hx⟩
          · unfold observe
            split
            · exact ⟨by simp, by simp; omega, hx⟩
            · split
              · exact ⟨by simp, by simp; omega, by simp; omega⟩
              · exact ⟨by simp, by simp; omega, by simp; omega⟩
      | revised r =>
        simp only [advance]
        cases fault c m.clock r.aircraft r.time with
        | some y => exact ⟨by simp, by simp; omega, hx⟩
        | none =>
          simp only
          split
          · split
            · exact ⟨by simp, by simp, by simp⟩
            · exact ⟨by simp, by simp; omega, hx⟩
          · exact ⟨by simp, by simp; omega, hx⟩
      | reported key time =>
        simp only [advance]
        cases fault c m.clock key.aircraft time with
        | some y => exact ⟨by simp, by simp; omega, hx⟩
        | none => exact ⟨by simp, by simp; omega, hx⟩
      | gap => exact ⟨by simp, by simp [advance]; omega, hx⟩
    · exact ⟨by simp, by simp; omega, hx⟩

/-- The words of the hold at the vertex `origin` before any record. -/
def initialWords (origin : UInt64) : Words := ⟨0, 0, origin, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem initial_view (c : Config) {origin : UInt64} (ho : c.origin = ⟨origin.toNat⟩) :
    (initialWords origin).canonical = true ∧ (initialWords origin).view c = (initial c).view := by
  refine ⟨by simp [initialWords, Words.canonical], ?_⟩
  simp [initialWords, Words.view, initial, Monitor.view, Leg.hold, ho, statusOf]

theorem ne_top {x : UInt64} {n : Nat} (h : x.toNat = n) (hn : n + 1 < 2 ^ 64) : x ≠ top := by
  intro hx
  rw [hx] at h
  simp [top] at h
  omega

/-- One call against the source step: from canonical words that denote the monitor's view, with
a faithful lookup and counts below the largest word, the call returns canonical words that denote
the view after the record that the entry denotes. -/
theorem taxi_step {c : Config} {routes : Nat → List Step × Vertex} {m : Monitor} {w : Words}
    {k : Lookup} {e : Entry} (hw : w.canonical = true) (hv : w.view c = m.view)
    (hn : m.count + 1 < 2 ^ 64) (ht : m.taken ≤ m.count) (hx : m.crossed ≤ m.taken)
    (hf : Faithful c m k (e.decode routes)) :
    (taxi w k e).1.canonical = true ∧ (taxi w k e).1.view c = (step c m (e.decode routes)).view ∧
      (taxi w k e).2 = if e.wellFormed then 0 else 1 := by
  have hcount : w.count.toNat = m.count := congrArg View.count hv
  have htaken : w.taken.toNat = m.taken := congrArg View.taken hv
  have hcrossed : w.crossed.toNat = m.crossed := congrArg View.crossed hv
  obtain ⟨h1, h2⟩ := taxi_view (routes := routes) (e := e) hw hf.range hf.aircraft
    (ne_top hcount hn) (ne_top htaken (by omega)) (ne_top hcrossed (by omega))
  refine ⟨canonical_taxi hw k e, ?_, h2⟩
  rw [h1, hv, hf.ahead, step_view]
  exact View.step_valid hf.valid

def Words.feed (w : Words) : List (Entry × Lookup) → Words
  | [] => w
  | (e, k) :: rest => (taxi w k e).1.feed rest

theorem feed_append (w : Words) (xs : List (Entry × Lookup)) (x : Entry × Lookup) :
    w.feed (xs ++ [x]) = (taxi (w.feed xs) x.2 x.1).1 := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih => exact ih _

/-- The records that the entries of the calls denote. -/
def records (routes : Nat → List Step × Vertex) (xs : List (Entry × Lookup)) : List Record :=
  xs.map fun x => x.1.decode routes

/-- A host's calls are faithful when the lookup of every call is faithful to the monitor of the
records before it. -/
def Faithfully (c : Config) (routes : Nat → List Step × Vertex) (xs : List (Entry × Lookup)) :
    Prop :=
  ∀ i x, xs[i]? = some x → Faithful c (run c (records routes (xs.take i))) x.2 (x.1.decode routes)

/-- From the initial words, calls with faithful lookups reach canonical words that denote the
monitor of the records that the entries denote, for any number of calls below `2 ^ 64`. -/
theorem feed_run (c : Config) (routes : Nat → List Step × Vertex) {origin : UInt64}
    (ho : c.origin = ⟨origin.toNat⟩) (xs : List (Entry × Lookup)) (small : xs.length < 2 ^ 64)
    (faithful : Faithfully c routes xs) :
    ((initialWords origin).feed xs).canonical = true ∧
      ((initialWords origin).feed xs).view c = (run c (records routes xs)).view := by
  induction xs using snoc_induction with
  | nil => exact initial_view c ho
  | snoc xs x ih =>
    have hlen : xs.length + 1 < 2 ^ 64 := by simpa using small
    have prefix_ : Faithfully c routes xs := fun i y hy => by
      have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hy).1
      have := faithful i y (by rw [List.getElem?_append_left hi]; exact hy)
      rwa [List.take_append_of_le_length (Nat.le_of_lt hi)] at this
    obtain ⟨hw, hv⟩ := ih (by omega) prefix_
    have last := faithful xs.length x (by simp)
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at last
    obtain ⟨hc, ht, hx⟩ := run_counts c (records routes xs)
    have hlen' : (records routes xs).length = xs.length := List.length_map _
    obtain ⟨h1, h2, -⟩ := taxi_step hw hv (by omega) ht hx last
    rw [feed_append, records, List.map_append, List.map_singleton, run_append]
    exact ⟨h1, h2⟩

/-- The status words after faithful calls are the status that the independent specification
assigns to the records that the entries denote. -/
theorem feed_judged (c : Config) (routes : Nat → List Step × Vertex) {origin : UInt64}
    (ho : c.origin = ⟨origin.toNat⟩) (xs : List (Entry × Lookup)) (small : xs.length < 2 ^ 64)
    (faithful : Faithfully c routes xs) :
    Judged c (records routes xs)
      (statusOf ((initialWords origin).feed xs).verdict ((initialWords origin).feed xs).index) := by
  have h := congrArg View.status (feed_run c routes ho xs small faithful).2
  exact (run_iff c _ _).mp h.symm

end Demos.ATC.Taxi
