module

public import Demos.ATC.TaxiProof
public import Demos.ATC.Itinerary

@[expose] public section

/-! Paragraph 3-7-2(c) of FAA Order JO 7110.65BB as this simulation reads it.  An aircraft
receives an explicit crossing clearance for each runway that its route crosses, and it completes
one crossing before the clearance of the next is issued.  The exception lets one clearance name
several successive crossings individually, at an airport whose taxi distances between successive
runway centerlines are at most 1300 feet, after the Service Area Director of Air Traffic
Operations approved multiple crossings there.  The approval and the distances are facts about
the airport that the caller supplies.

The monitor of `Demos.ATC.TaxiCheck` applies the project's rule at the use of each crossing: the
single grant over its physical strip for its own visit and point when the aircraft enters it, and
the completion report of the preceding crossing.  The monitor's input carries no issue time of a
grant, so no theorem here relates the monitor's streams to the conditions on issue below.
`single_clears` shows that clearances issued one at a time, each after the preceding crossing is
complete, meet those conditions at every site.  Meeting the criterion of the exception grants no
movement: the monitor takes no site facts and no clearances.  The last section relates an
admitted revision to a trip of `Demos.ATC.Routing.Trip`, whose visits' episodes are the visit keys
of its crossings. -/

namespace Demos.ATC.Taxi

/-- Facts about an airport for the exception.  `approval` is the time at which the Service Area
Director of Air Traffic Operations approved multiple runway crossings there, if ever.
`distance p q` is the taxi distance in feet, along the route, from the centerline of the runway
crossed at `p` to the centerline of the runway crossed at `q`, when known. -/
structure Site where
  approval : Option Nat
  distance : Point → Point → Option Nat

/-- The criterion of the exception for a clearance issued at `issued` that names the crossings
`points` in order: approval earlier than `issued`, and for each crossing and the next, distinct
physical runways and a known taxi distance of at most 1300 feet between their centerlines. -/
def Eligible (site : Site) (issued : Nat) (points : List Point) : Prop :=
  (∃ a, site.approval = some a ∧ a < issued) ∧
    ∀ x ∈ points.zip points.tail, x.1.runway ≠ x.2.runway ∧
      ∃ d, site.distance x.1 x.2 = some d ∧ d ≤ 1300

def eligible (site : Site) (issued : Nat) (points : List Point) : Bool :=
  (match site.approval with
    | some a => decide (a < issued)
    | none => false) &&
  (points.zip points.tail).all fun x =>
    decide (x.1.runway ≠ x.2.runway) &&
      match site.distance x.1 x.2 with
      | some d => decide (d ≤ 1300)
      | none => false

theorem eligible_iff {site : Site} {issued : Nat} {points : List Point} :
    eligible site issued points = true ↔ Eligible site issued points := by
  unfold eligible Eligible
  rw [Bool.and_eq_true, List.all_eq_true]
  apply and_congr
  · cases site.approval <;> simp
  · apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    rw [Bool.and_eq_true, decide_eq_true_eq]
    apply and_congr Iff.rfl
    cases site.distance x.1 x.2 <;> simp

/-- An explicit crossing clearance: the time of issue and the crossings that it names
individually, in route order. -/
structure Clearance where
  issued : Nat
  points : List Point
  deriving DecidableEq, Repr

/-- The clearances `log`, in order of issue, against the crossings `points` of the route from the
`k`-th on, where `done` lists the times at which the aircraft completed its crossings in order.
Each clearance names at least one crossing and the next crossings of the route, each
individually.  A clearance after the first crossing is issued later than the completion of the
crossing before its first.  Each crossing that it names is completed, if at all, later than the
clearance.  A clearance that names several crossings meets the criterion of the exception. -/
def Clears (site : Site) (done : List Nat) : Nat → List Clearance → List Point → Prop
  | _, [], _ => True
  | k, cl :: rest, points =>
    cl.points ≠ [] ∧ points.take cl.points.length = cl.points ∧
      (k = 0 ∨ ∃ d, done[k - 1]? = some d ∧ d < cl.issued) ∧
      (∀ j < cl.points.length, ∀ d, done[k + j]? = some d → cl.issued < d) ∧
      (2 ≤ cl.points.length → Eligible site cl.issued cl.points) ∧
      Clears site done (k + cl.points.length) rest (points.drop cl.points.length)

def clears (site : Site) (done : List Nat) : Nat → List Clearance → List Point → Bool
  | _, [], _ => true
  | k, cl :: rest, points =>
    !cl.points.isEmpty && points.take cl.points.length == cl.points &&
      (k == 0 || match done[k - 1]? with
        | some d => decide (d < cl.issued)
        | none => false) &&
      (List.range cl.points.length).all (fun j =>
        match done[k + j]? with
        | some d => decide (cl.issued < d)
        | none => true) &&
      (cl.points.length < 2 || eligible site cl.issued cl.points) &&
      clears site done (k + cl.points.length) rest (points.drop cl.points.length)

theorem clears_iff {site : Site} {done : List Nat} {k : Nat} {log : List Clearance}
    {points : List Point} :
    clears site done k log points = true ↔ Clears site done k log points := by
  induction log generalizing k points with
  | nil => simp [clears, Clears]
  | cons cl rest ih =>
    simp only [clears, Clears, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      beq_iff_eq, Bool.or_eq_true, List.all_eq_true, List.mem_range, ih, eligible_iff,
      decide_eq_true_eq, and_assoc]
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr
    · apply or_congr Iff.rfl
      cases done[k - 1]? <;> simp
    apply and_congr
    · apply forall_congr'
      intro j
      apply imp_congr_right
      intro _
      cases done[k + j]? <;> simp
    apply and_congr _ Iff.rfl
    constructor
    · rintro (h | h) hn
      · omega
      · exact h
    · intro h
      by_cases hn : 2 ≤ cl.points.length
      · exact .inr (h hn)
      · exact .inl (by omega)

/-- 3-7-2(c) for a complete trip: the clearances name every crossing of the route once, in
order, under the conditions of `Clears`. -/
def Cleared (site : Site) (done : List Nat) (log : List Clearance) (points : List Point) : Prop :=
  log.flatMap Clearance.points = points ∧ Clears site done 0 log points

/-- Clearances that each name one crossing, in route order, each issued later than the completion
of the crossing before it and earlier than the completion of its own, meet the conditions at
every site.  The one-at-a-time rule never relies on the exception. -/
theorem single_clears (site : Site) {done : List Nat} {k : Nat} {log : List Clearance}
    {points : List Point} (hlog : log.map Clearance.points = points.map ([·]))
    (hprev : ∀ (i : Nat) (cl : Clearance), log[i]? = some cl →
      k + i = 0 ∨ ∃ d, done[k + i - 1]? = some d ∧ d < cl.issued)
    (hown : ∀ (i : Nat) (cl : Clearance) (d : Nat), log[i]? = some cl → done[k + i]? = some d →
      cl.issued < d) :
    Clears site done k log points := by
  induction log generalizing k points with
  | nil => trivial
  | cons cl rest ih =>
    cases points with
    | nil => cases hlog
    | cons p ps =>
      simp only [List.map_cons, List.cons.injEq] at hlog
      obtain ⟨hp, hrest⟩ := hlog
      have hk := hprev 0 cl rfl
      simp only [Nat.add_zero] at hk
      refine ⟨by simp [hp], by simp [hp], hk.imp_right id, fun j hj d hd => ?_, ?_, ?_⟩
      · rw [hp] at hj
        obtain rfl : j = 0 := by simp at hj; omega
        exact hown 0 cl d rfl hd
      · intro h2
        rw [hp] at h2
        simp at h2
      · rw [hp]
        refine ih hrest (fun i cl' hi => ?_) (fun i cl' d hi hd => ?_)
        · have := hprev (i + 1) cl' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
        · exact hown (i + 1) cl' d (by simpa using hi)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hd)

/-- A complete log of single clearances under the conditions of `single_clears` meets 3-7-2(c)
as read here, at every site. -/
theorem single_cleared (site : Site) {done : List Nat} {log : List Clearance}
    {points : List Point} (hlog : log.map Clearance.points = points.map ([·]))
    (hprev : ∀ (i : Nat) (cl : Clearance), log[i]? = some cl →
      i = 0 ∨ ∃ d, done[i - 1]? = some d ∧ d < cl.issued)
    (hown : ∀ (i : Nat) (cl : Clearance) (d : Nat), log[i]? = some cl → done[i]? = some d →
      cl.issued < d) :
    Cleared site done log points := by
  refine ⟨?_, single_clears site hlog (by simpa using hprev) (by simpa using hown)⟩
  clear hprev hown
  induction log generalizing points with
  | nil => cases points <;> simp_all
  | cons cl rest ih =>
    cases points with
    | nil => simp at hlog
    | cons p ps =>
      simp only [List.map_cons, List.cons.injEq] at hlog
      simp [List.flatMap_cons, hlog.1, ih hlog.2]

/-! ## The single grant over a physical strip -/

open Authority in
/-- The grant that the caller reads for the runway `r` from the slots of the shared authority,
whose episodes are visit keys and whose plans fix their crossing points.  A departure owner reads
as a reservation. -/
def readGrant (setup : Setup Key) (slots : Runway → Option (Owner Key)) (r : Runway) : Grant :=
  match slots r with
  | none => .vacant
  | some (.crossing e) => .crossing e (setup.plan e).crossing.point
  | some (.departure _ a o) => .reservation ⟨r, a, o⟩

open Authority in
/-- A crossing grant read from the shared authority is the single owner of the strip: the crossing
episode of that visit key, whose plan crosses at that point. -/
theorem readGrant_crossing {setup : Setup Key} {slots : Runway → Option (Owner Key)}
    {r : Runway} {key : Key} {p : Point} :
    readGrant setup slots r = .crossing key p ↔
      slots r = some (.crossing key) ∧ (setup.plan key).crossing.point = p := by
  unfold readGrant
  cases slots r with
  | none => simp
  | some u =>
    cases u with
    | crossing e =>
      simp only [Grant.crossing.injEq, Option.some.injEq, Owner.crossing.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    | departure => simp

open Authority in
/-- A crossing that continues the route, with its grant read from the shared authority over its
strip, holds that strip by the crossing episode of its own visit, and the visit's plan crosses at
the observed point.  The shared authority admits one owner per strip at a time
(`Demos.ATC.Authority.exclusive`). -/
theorem crossing_owner {c : Config} {rs : List Record} {s : Sighting} {p : Point}
    {setup : Setup Key} {slots : Runway → Option (Owner Key)}
    (h : (run c (rs ++ [.moved s])).status = .tracking) (hp : s.edge.crosses = some p)
    (hg : s.grant = readGrant setup slots p.runway) :
    slots p.runway = some (.crossing ((run c rs).key c)) ∧
      (setup.plan ((run c rs).key c)).crossing.point = p := by
  have := (crossing_grant h hp).1
  rw [hg] at this
  exact readGrant_crossing.mp this

/-! ## Itinerary visits -/

open Routing Authority

/-- One visit for each requirement from position `i` on, whose episode is the key of the aircraft,
the revision `number`, and the requirement's position. -/
def visitsFrom (aircraft : Aircraft) (number : Nat) : Nat → List Requirement → List (Visit Key)
  | _, [] => []
  | i, q :: qs => ⟨q, ⟨aircraft, number, i⟩⟩ :: visitsFrom aircraft number (i + 1) qs

/-- The itinerary of a revision with the requirements `reqs` of its route. -/
def Revision.trip (r : Revision) (reqs : List Requirement) : Trip Key :=
  ⟨r.aircraft, r.start, r.steps, r.goal, visitsFrom r.aircraft r.number 0 reqs⟩

theorem visitsFrom_requirements (aircraft : Aircraft) (number i : Nat)
    (reqs : List Requirement) :
    (visitsFrom aircraft number i reqs).map Visit.requirement = reqs := by
  induction reqs generalizing i with
  | nil => rfl
  | cons q qs ih => exact congrArg (q :: ·) (ih (i + 1))

theorem visitsFrom_episodes (aircraft : Aircraft) (number i : Nat) (reqs : List Requirement) :
    ((visitsFrom aircraft number i reqs).map Visit.episode).Nodup ∧
      ∀ k ∈ (visitsFrom aircraft number i reqs).map Visit.episode,
        k.aircraft = aircraft ∧ k.revision = number ∧ i ≤ k.ordinal := by
  induction reqs generalizing i with
  | nil => exact ⟨.nil, nofun⟩
  | cons q qs ih =>
    obtain ⟨nodup, bound⟩ := ih (i + 1)
    refine ⟨List.nodup_cons.mpr ⟨fun mem => ?_, nodup⟩, ?_⟩
    · have := (bound _ mem).2.2
      exact absurd this (Nat.not_succ_le_self i)
    · intro k mem
      simp only [visitsFrom, List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · obtain ⟨ha, hn, hi⟩ := bound k mem
        exact ⟨ha, hn, by omega⟩

/-- A revision whose route the validator accepts is a valid trip, with one episode for each
crossing visit, for any plans of those episodes that `Demos.ATC.Routing.Visit.Matches` accepts. -/
theorem trip_valid {c : Config} {setup : Setup Key} {r : Revision} {reqs : List Requirement}
    (hfield : setup.field = c.airport) (hair : c.graph.airport = c.airport.name)
    (route : Route c.airport c.graph r.start r.steps r.goal reqs)
    (plans : ∀ w ∈ (r.trip reqs).visits, w.Matches setup (r.trip reqs)) :
    Trip.Valid setup c.graph (r.trip reqs) := by
  refine ⟨hfield ▸ hair, ?_, (visitsFrom_episodes _ _ _ _).1, plans⟩
  rw [Revision.trip, visitsFrom_requirements, hfield]
  exact route

theorem visitsFrom_grants (c : Config) (l : Leg) (i : Nat) (reqs : List Requirement) :
    (visitsFrom c.aircraft l.number i reqs).map
        (fun w => Grant.crossing w.episode w.requirement.crossing.point) =
      reqs.mapIdx fun j q => .crossing ⟨c.aircraft, l.number, i + j⟩ q.crossing.point := by
  induction reqs generalizing i with
  | nil => rfl
  | cons q qs ih =>
    rw [List.mapIdx_cons, visitsFrom, List.map_cons, ih (i + 1)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The grants of a leg's crossings are the grants of its itinerary's visits, each at its
requirement's point. -/
theorem grants_trip (c : Config) (r : Revision) (reqs : List Requirement)
    (ha : r.aircraft = c.aircraft) :
    r.leg.grants c reqs =
      (r.trip reqs).visits.map fun w => .crossing w.episode w.requirement.crossing.point := by
  rw [Revision.trip, ha, Leg.grants]
  have := visitsFrom_grants c r.leg 0 reqs
  simp only [Nat.zero_add] at this
  exact this.symm

/-- A complete leg follows a trip: its route has the requirements of the trip's visits, the
crossing sightings after its revision use, in order, the grants of the trip's visits at their
points, and the trip is valid for any plans of its episodes that
`Demos.ATC.Routing.Visit.Matches` accepts. -/
theorem complete_itinerary {c : Config} {rs : List Record} {setup : Setup Key}
    (h : (run c rs).complete = true) (hfield : setup.field = c.airport) :
    ∃ pre r post reqs, rs = pre ++ .revised r :: post ∧ r.leg = (run c rs).leg ∧
      Route c.airport c.graph r.start r.steps r.goal reqs ∧
      edges post = segments r.start r.steps ∧
      crossingGrants post =
        (r.trip reqs).visits.map (fun w => .crossing w.episode w.requirement.crossing.point) ∧
      ((∀ w ∈ (r.trip reqs).visits, w.Matches setup (r.trip reqs)) →
        Trip.Valid setup c.graph (r.trip reqs)) := by
  obtain ⟨pre, r, post, reqs, hrs, hleg, hra, -, hair, route, hedges, hgr, -, -⟩ :=
    complete_trip h
  exact ⟨pre, r, post, reqs, hrs, hleg, route, hedges, hgr.trans (grants_trip c r reqs hra),
    trip_valid hfield hair route⟩

end Demos.ATC.Taxi
