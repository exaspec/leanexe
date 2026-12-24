module

public import Demos.ATC.TaxiRule

@[expose] public section

/-! The issuance check of 3-7-2(c) on words.  The host calls `issue` once for each crossing that a
clearance names, with the clearance's time of issue, the crossing's position in the clearance and
among the route's crossings, the visit that it names, and the facts of the airport and the
movement record: the route's crossing at that position, the completion times of the crossing
before it and of the crossing itself, the approval of multiple crossings, and the runway and taxi
distance of the clearance's previous crossing.  `issueCalls_iff` relates the calls of a whole log
to `Clears`, and `linked` relates them to a leg of the movement monitor, in progress or complete,
through the visits' keys and the crossings' completion times.  The calls grant no movement. -/

namespace Demos.ATC.Taxi

open Routing

/-- One crossing that a clearance names, in words, with the facts that the host supplies.  The
clearance was issued at `issued`, names `size` crossings, and this one is at `position` from 0.  It
names the visit of `holder` under `revision` at `ordinal`, the position among the route's
crossings, and the point `airport`, `strip`, `point`.  `aircraft` and `current` are the aircraft and
the revision in force.  The route's crossing at `ordinal` is `routeAirport`, `routeStrip`,
`routePoint` when `routed` is 1.  The crossing before `ordinal` was completed at `prior` when
`priorKnown` is 1, and this one at `own` when `ownKnown` is 1.  The airport's approval of multiple
crossings has the time `approval` when `approved` is 1.  The clearance's previous crossing is on
the runway `previousAirport`, `previousStrip`, at a taxi distance of `distance` feet when
`measured` is 1. -/
structure Issue where
  issued : UInt64
  position : UInt64
  size : UInt64
  holder : UInt64
  revision : UInt64
  ordinal : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  aircraft : UInt64
  current : UInt64
  routed : UInt64
  routeAirport : UInt64
  routeStrip : UInt64
  routePoint : UInt64
  priorKnown : UInt64
  prior : UInt64
  ownKnown : UInt64
  own : UInt64
  approved : UInt64
  approval : UInt64
  previousAirport : UInt64
  previousStrip : UInt64
  measured : UInt64
  distance : UInt64
  deriving DecidableEq, Repr

/-- 0 when the crossing meets the conditions of 3-7-2(c) as read here, otherwise the first failed
check: 1 a flag word above 1, 2 a position outside the clearance, 3 a visit of another aircraft or
revision, 4 a point other than the route's crossing at `ordinal`, 5 the first crossing of a clearance
issued no later than the completion of the crossing before it, 6 a crossing completed no later than
the clearance, 7 several crossings without approval earlier than the clearance, 8 two successive
crossings of one physical runway, and 9 a taxi distance unknown or above 1300 feet. -/
def issue (x : Issue) : UInt64 :=
  if x.routed ≤ 1 ∧ x.priorKnown ≤ 1 ∧ x.ownKnown ≤ 1 ∧ x.approved ≤ 1 ∧ x.measured ≤ 1 then
    if x.position < x.size then
      if x.holder = x.aircraft ∧ x.revision = x.current then
        if x.routed = 1 ∧ x.airport = x.routeAirport ∧ x.strip = x.routeStrip ∧
            x.point = x.routePoint then
          if 0 < x.position ∨ x.ordinal = 0 ∨ x.priorKnown = 1 ∧ x.prior < x.issued then
            if x.ownKnown = 0 ∨ x.issued < x.own then
              if x.size < 2 ∨ x.approved = 1 ∧ x.approval < x.issued then
                if x.position = 0 then 0
                else if x.previousAirport = x.airport ∧ x.previousStrip = x.strip then 8
                else if x.measured = 1 ∧ x.distance ≤ 1300 then 0
                else 9
              else 7
            else 6
          else 5
        else 4
      else 3
    else 2
  else 1

theorem issue_eq_zero (x : Issue) :
    issue x = 0 ↔
      (x.routed ≤ 1 ∧ x.priorKnown ≤ 1 ∧ x.ownKnown ≤ 1 ∧ x.approved ≤ 1 ∧ x.measured ≤ 1) ∧
      x.position < x.size ∧ (x.holder = x.aircraft ∧ x.revision = x.current) ∧
      (x.routed = 1 ∧ x.airport = x.routeAirport ∧ x.strip = x.routeStrip ∧
        x.point = x.routePoint) ∧
      (0 < x.position ∨ x.ordinal = 0 ∨ x.priorKnown = 1 ∧ x.prior < x.issued) ∧
      (x.ownKnown = 0 ∨ x.issued < x.own) ∧
      (x.size < 2 ∨ x.approved = 1 ∧ x.approval < x.issued) ∧
      (x.position = 0 ∨ ¬ (x.previousAirport = x.airport ∧ x.previousStrip = x.strip) ∧
        x.measured = 1 ∧ x.distance ≤ 1300) := by
  unfold issue
  by_cases h1 : x.routed ≤ 1 ∧ x.priorKnown ≤ 1 ∧ x.ownKnown ≤ 1 ∧ x.approved ≤ 1 ∧ x.measured ≤ 1
  · rw [ite_eq_left h1]
    by_cases h2 : x.position < x.size
    · rw [ite_eq_left h2]
      by_cases h3 : x.holder = x.aircraft ∧ x.revision = x.current
      · rw [ite_eq_left h3]
        by_cases h4 : x.routed = 1 ∧ x.airport = x.routeAirport ∧ x.strip = x.routeStrip ∧ x.point = x.routePoint
        · rw [ite_eq_left h4]
          by_cases h5 : 0 < x.position ∨ x.ordinal = 0 ∨ x.priorKnown = 1 ∧ x.prior < x.issued
          · rw [ite_eq_left h5]
            by_cases h6 : x.ownKnown = 0 ∨ x.issued < x.own
            · rw [ite_eq_left h6]
              by_cases h7 : x.size < 2 ∨ x.approved = 1 ∧ x.approval < x.issued
              · rw [ite_eq_left h7]
                by_cases h8 : x.position = 0
                · rw [ite_eq_left h8]
                  exact iff_of_true rfl ⟨h1, h2, h3, h4, h5, h6, h7, .inl h8⟩
                rw [ite_eq_right h8]
                by_cases h9 : x.previousAirport = x.airport ∧ x.previousStrip = x.strip
                · rw [ite_eq_left h9]
                  refine iff_of_false (by decide) fun h => ?_
                  rcases h.2.2.2.2.2.2.2 with h | h
                  · exact h8 h
                  · exact h.1 h9
                rw [ite_eq_right h9]
                by_cases h10 : x.measured = 1 ∧ x.distance ≤ 1300
                · rw [ite_eq_left h10]
                  exact iff_of_true rfl ⟨h1, h2, h3, h4, h5, h6, h7, .inr ⟨h9, h10⟩⟩
                · rw [ite_eq_right h10]
                  refine iff_of_false (by decide) fun h => ?_
                  rcases h.2.2.2.2.2.2.2 with h | h
                  · exact h8 h
                  · exact h10 h.2
              · rw [ite_eq_right h7]; exact iff_of_false (by decide) fun h => h7 h.2.2.2.2.2.2.1
            · rw [ite_eq_right h6]; exact iff_of_false (by decide) fun h => h6 h.2.2.2.2.2.1
          · rw [ite_eq_right h5]; exact iff_of_false (by decide) fun h => h5 h.2.2.2.2.1
        · rw [ite_eq_right h4]; exact iff_of_false (by decide) fun h => h4 h.2.2.2.1
      · rw [ite_eq_right h3]; exact iff_of_false (by decide) fun h => h3 h.2.2.1
    · rw [ite_eq_right h2]; exact iff_of_false (by decide) fun h => h2 h.2.1
  · rw [ite_eq_right h1]; exact iff_of_false (by decide) fun h => h1 h.1

/-! ## The calls for a clearance log -/

theorem word_toNat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem word_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a.toUInt64 = b.toUInt64 ↔ a = b := by
  rw [← UInt64.toNat_inj, word_toNat ha, word_toNat hb]

theorem word_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a.toUInt64 < b.toUInt64 ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, word_toNat ha, word_toNat hb]

theorem word_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a.toUInt64 ≤ b.toUInt64 ↔ a ≤ b := by
  rw [UInt64.le_iff_toNat_le, word_toNat ha, word_toNat hb]

/-- A point whose keys fit in words. -/
def Fitted (p : Point) : Prop :=
  p.runway.airport.key < 2 ^ 64 ∧ p.runway.strip.key < 2 ^ 64 ∧ p.intersection.key < 2 ^ 64

def nowhere : Point := ⟨⟨⟨0⟩, ⟨0⟩⟩, ⟨0⟩⟩

theorem point_eq {p q : Point} (hp : Fitted p) (hq : Fitted q) :
    (p.runway.airport.key.toUInt64 = q.runway.airport.key.toUInt64 ∧
      p.runway.strip.key.toUInt64 = q.runway.strip.key.toUInt64 ∧
      p.intersection.key.toUInt64 = q.intersection.key.toUInt64) ↔ p = q := by
  rw [word_eq hp.1 hq.1, word_eq hp.2.1 hq.2.1, word_eq hp.2.2 hq.2.2]
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨i⟩⟩ := p
  obtain ⟨⟨⟨a'⟩, ⟨b'⟩⟩, ⟨i'⟩⟩ := q
  simp [and_assoc]

theorem runway_eq {p q : Point} (hp : Fitted p) (hq : Fitted q) :
    (p.runway.airport.key.toUInt64 = q.runway.airport.key.toUInt64 ∧
      p.runway.strip.key.toUInt64 = q.runway.strip.key.toUInt64) ↔ p.runway = q.runway := by
  rw [word_eq hp.1 hq.1, word_eq hp.2.1 hq.2.1]
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨i⟩⟩ := p
  obtain ⟨⟨⟨a'⟩, ⟨b'⟩⟩, ⟨i'⟩⟩ := q
  simp

def known : Option Nat → UInt64
  | none => 0
  | some _ => 1

def value : Option Nat → UInt64
  | none => 0
  | some n => n.toUInt64

/-- The call for the `j`-th crossing that the clearance `cl` names, where the clearance starts at
position `k` of the route's crossings and `points` lists the route's crossings from `k` on. -/
def element (aircraft current : UInt64) (site : Site) (done : List Nat) (k : Nat) (cl : Clearance)
    (points : List Point) (j : Nat) : Issue :=
  let q := cl.points.getD j nowhere
  let p := cl.points.getD (j - 1) nowhere
  let r := points.getD j nowhere
  ⟨cl.issued.toUInt64, j.toUInt64, cl.points.length.toUInt64, aircraft, current, (k + j).toUInt64,
    q.runway.airport.key.toUInt64, q.runway.strip.key.toUInt64, q.intersection.key.toUInt64,
    aircraft, current, if j < points.length then 1 else 0,
    r.runway.airport.key.toUInt64, r.runway.strip.key.toUInt64, r.intersection.key.toUInt64,
    known done[k - 1]?, value done[k - 1]?, known done[k + j]?, value done[k + j]?,
    known site.approval, value site.approval,
    p.runway.airport.key.toUInt64, p.runway.strip.key.toUInt64,
    known (site.distance p q), value (site.distance p q)⟩

/-- Values of the log and the airport that fit in words. -/
structure Within (site : Site) (done : List Nat) (k : Nat) (log : List Clearance)
    (points : List Point) : Prop where
  route : ∀ p ∈ points, Fitted p
  named : ∀ cl ∈ log, ∀ p ∈ cl.points, Fitted p
  issued : ∀ cl ∈ log, cl.issued < 2 ^ 64
  done : ∀ d ∈ done, d < 2 ^ 64
  approval : ∀ a, site.approval = some a → a < 2 ^ 64
  distance : ∀ p q d, site.distance p q = some d → d < 2 ^ 64
  count : k + (log.flatMap Clearance.points).length < 2 ^ 64

theorem nowhere_fits : Fitted nowhere := by simp [Fitted, nowhere]

theorem known_value {o : Option Nat} (ho : ∀ n, o = some n → n < 2 ^ 64) (b : Nat)
    (hb : b < 2 ^ 64) :
    (known o = 1 ∧ value o < b.toUInt64 ↔ ∃ d, o = some d ∧ d < b) ∧
    (known o = 0 ∨ b.toUInt64 < value o ↔ ∀ d, o = some d → b < d) ∧
    (known o = 1 ∧ value o ≤ b.toUInt64 ↔ ∃ d, o = some d ∧ d ≤ b) := by
  cases o with
  | none => simp [known, value]
  | some n =>
    have hn := ho n rfl
    simp [known, value, word_lt hn hb, word_lt hb hn, word_le hn hb]

theorem known_le (o : Option Nat) : known o ≤ 1 := by cases o <;> simp [known]

theorem getD_fits {l : List Point} (h : ∀ p ∈ l, Fitted p) (j : Nat) : Fitted (l.getD j nowhere) := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact nowhere_fits
  | some p => exact h p (List.mem_of_getElem? hj)

/-- One call of a clearance's crossing: code 0 exactly when the route's crossing at this position
is the named point, the first crossing of the clearance follows the completion of the crossing
before it, the named crossing completes after the clearance if at all, a clearance of several
crossings has earlier approval, and a crossing after the first is on another physical runway than
the one before it, at a known distance of at most 1300 feet. -/
theorem element_ok {aircraft current : UInt64} {site : Site} {done : List Nat} {k : Nat}
    {cl : Clearance} {points : List Point} {j : Nat} (hj : j < cl.points.length)
    (hpts : ∀ p ∈ points, Fitted p) (hnamed : ∀ p ∈ cl.points, Fitted p)
    (hiss : cl.issued < 2 ^ 64) (hdone : ∀ d ∈ done, d < 2 ^ 64)
    (happ : ∀ a, site.approval = some a → a < 2 ^ 64)
    (hdist : ∀ p q d, site.distance p q = some d → d < 2 ^ 64)
    (hcount : k + cl.points.length < 2 ^ 64) :
    issue (element aircraft current site done k cl points j) = 0 ↔
      points[j]? = some (cl.points.getD j nowhere) ∧
      (j = 0 → k = 0 ∨ ∃ d, done[k - 1]? = some d ∧ d < cl.issued) ∧
      (∀ d, done[k + j]? = some d → cl.issued < d) ∧
      (2 ≤ cl.points.length → ∃ a, site.approval = some a ∧ a < cl.issued) ∧
      (j ≠ 0 → (cl.points.getD (j - 1) nowhere).runway ≠ (cl.points.getD j nowhere).runway ∧
        ∃ d, site.distance (cl.points.getD (j - 1) nowhere) (cl.points.getD j nowhere) = some d ∧
          d ≤ 1300) := by
  have hq := getD_fits hnamed j
  have hp := getD_fits hnamed (j - 1)
  have hr := getD_fits hpts j
  have hjw : j < 2 ^ 64 := by omega
  have hmw : cl.points.length < 2 ^ 64 := by omega
  have hkj : k + j < 2 ^ 64 := by omega
  have hdo : ∀ i, ∀ d, done[i]? = some d → d < 2 ^ 64 :=
    fun i d h => hdone d (List.mem_of_getElem? h)
  rw [issue_eq_zero]
  simp only [element]
  have flags : (((if j < points.length then (1 : UInt64) else 0) ≤ 1 ∧
      known done[k - 1]? ≤ 1 ∧ known done[k + j]? ≤ 1 ∧ known site.approval ≤ 1 ∧
      known (site.distance (cl.points.getD (j - 1) nowhere) (cl.points.getD j nowhere)) ≤ 1)) := by
    refine ⟨?_, known_le _, known_le _, known_le _, known_le _⟩
    split <;> decide
  have position : j.toUInt64 < cl.points.length.toUInt64 := (word_lt hjw hmw).mpr hj
  have routed : ((if j < points.length then (1 : UInt64) else 0) = 1 ∧
      (cl.points.getD j nowhere).runway.airport.key.toUInt64 =
        (points.getD j nowhere).runway.airport.key.toUInt64 ∧
      (cl.points.getD j nowhere).runway.strip.key.toUInt64 =
        (points.getD j nowhere).runway.strip.key.toUInt64 ∧
      (cl.points.getD j nowhere).intersection.key.toUInt64 =
        (points.getD j nowhere).intersection.key.toUInt64) ↔
      points[j]? = some (cl.points.getD j nowhere) := by
    by_cases hl : j < points.length
    · rw [ite_eq_left hl, point_eq hq hr, List.getD_eq_getElem?_getD (l := points),
        List.getElem?_eq_getElem hl]
      simp [eq_comm]
    · rw [ite_eq_right hl, List.getElem?_eq_none (by omega)]
      simp
  have prior : (0 < j.toUInt64 ∨ (k + j).toUInt64 = 0 ∨
      known done[k - 1]? = 1 ∧ value done[k - 1]? < cl.issued.toUInt64) ↔
      (j = 0 → k = 0 ∨ ∃ d, done[k - 1]? = some d ∧ d < cl.issued) := by
    rw [(known_value (hdo (k - 1)) cl.issued hiss).1]
    have h0 : (0 < j.toUInt64) ↔ 0 < j := by
      rw [show (0 : UInt64) = (0 : Nat).toUInt64 from rfl, word_lt (by decide) hjw]
    have h1 : (k + j).toUInt64 = 0 ↔ k + j = 0 := by
      rw [show (0 : UInt64) = (0 : Nat).toUInt64 from rfl, word_eq hkj (by decide)]
    rw [h0, h1]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, false_implies, iff_true]
      exact .inl (by omega)
  have own := (known_value (hdo (k + j)) cl.issued hiss).2.1
  have approval : (cl.points.length.toUInt64 < 2 ∨
      known site.approval = 1 ∧ value site.approval < cl.issued.toUInt64) ↔
      (2 ≤ cl.points.length → ∃ a, site.approval = some a ∧ a < cl.issued) := by
    rw [(known_value happ cl.issued hiss).1]
    have : cl.points.length.toUInt64 < 2 ↔ cl.points.length < 2 := by
      rw [show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, word_lt hmw (by decide)]
    rw [this]
    by_cases h2 : cl.points.length < 2
    · simp [h2]; omega
    · simp only [h2, false_or]
      exact ⟨fun h _ => h, fun h => h (by omega)⟩
  have pair : (j.toUInt64 = 0 ∨
      ¬ ((cl.points.getD (j - 1) nowhere).runway.airport.key.toUInt64 =
          (cl.points.getD j nowhere).runway.airport.key.toUInt64 ∧
        (cl.points.getD (j - 1) nowhere).runway.strip.key.toUInt64 =
          (cl.points.getD j nowhere).runway.strip.key.toUInt64) ∧
      known (site.distance (cl.points.getD (j - 1) nowhere) (cl.points.getD j nowhere)) = 1 ∧
      value (site.distance (cl.points.getD (j - 1) nowhere) (cl.points.getD j nowhere)) ≤
        (1300 : Nat).toUInt64) ↔
      (j ≠ 0 → (cl.points.getD (j - 1) nowhere).runway ≠ (cl.points.getD j nowhere).runway ∧
        ∃ d, site.distance (cl.points.getD (j - 1) nowhere) (cl.points.getD j nowhere) = some d ∧
          d ≤ 1300) := by
    rw [runway_eq hp hq, (known_value (hdist _ _) 1300 (by decide)).2.2]
    have : j.toUInt64 = 0 ↔ j = 0 := by
      rw [show (0 : UInt64) = (0 : Nat).toUInt64 from rfl, word_eq hjw (by decide)]
    rw [this]
    by_cases hj0 : j = 0 <;> simp [hj0]
  have h1300 : (1300 : UInt64) = (1300 : Nat).toUInt64 := rfl
  rw [h1300]
  simp only [flags, position, true_and, and_self, routed, prior, own, approval, pair]

/-- The calls for the crossings that the clearance `cl` names: one for each, or one call that
fails for a clearance that names none. -/
def clearanceCalls (aircraft current : UInt64) (site : Site) (done : List Nat) (k : Nat)
    (cl : Clearance) (points : List Point) : List Issue :=
  (List.range (max 1 cl.points.length)).map (element aircraft current site done k cl points)

/-- The calls for a clearance log, in order of issue, against the route's crossings from position
`k` on. -/
def issueCalls (aircraft current : UInt64) (site : Site) (done : List Nat) :
    Nat → List Clearance → List Point → List Issue
  | _, [], _ => []
  | k, cl :: rest, points =>
    clearanceCalls aircraft current site done k cl points ++
      issueCalls aircraft current site done (k + cl.points.length) rest
        (points.drop cl.points.length)

theorem take_iff {points l : List Point} :
    (∀ j < l.length, points[j]? = some (l.getD j nowhere)) ↔ points.take l.length = l := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    split
    · next hj =>
      rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    · next hj => rw [List.getElem?_eq_none (by omega)]
  · intro h j hj
    have := congrArg (·[j]?) h
    simp only [List.getElem?_take, hj, ite_true] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl

theorem zip_tail {l : List Point} {P : Point → Point → Prop} :
    (∀ x ∈ l.zip l.tail, P x.1 x.2) ↔
      ∀ j < l.length, j ≠ 0 → P (l.getD (j - 1) nowhere) (l.getD j nowhere) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      have hz : (a :: b :: u).zip (b :: u) = (a, b) :: (b :: u).zip u := rfl
      simp only [List.tail_cons]
      rw [hz, List.forall_mem_cons]
      simp only [List.tail_cons] at ih
      rw [ih]
      constructor
      · rintro ⟨hab, rest⟩ j hj hj0
        cases j with
        | zero => exact absurd rfl hj0
        | succ j =>
          cases j with
          | zero => simpa using hab
          | succ j =>
            have := rest (j + 1) (by simp at hj ⊢; omega) (by omega)
            simpa using this
      · intro h
        refine ⟨by simpa using h 1 (by simp) (by omega), fun j hj hj0 => ?_⟩
        have := h (j + 1) (by simp at hj ⊢; omega) (by omega)
        cases j with
        | zero => exact absurd rfl hj0
        | succ j => simpa using this

/-- The calls of one clearance all return 0 exactly when it meets the conditions that `Clears`
states of it. -/
theorem clearance_ok {aircraft current : UInt64} {site : Site} {done : List Nat} {k : Nat}
    {cl : Clearance} {points : List Point}
    (hpts : ∀ p ∈ points, Fitted p) (hnamed : ∀ p ∈ cl.points, Fitted p)
    (hiss : cl.issued < 2 ^ 64) (hdone : ∀ d ∈ done, d < 2 ^ 64)
    (happ : ∀ a, site.approval = some a → a < 2 ^ 64)
    (hdist : ∀ p q d, site.distance p q = some d → d < 2 ^ 64)
    (hcount : k + cl.points.length < 2 ^ 64) :
    (∀ x ∈ clearanceCalls aircraft current site done k cl points, issue x = 0) ↔
      cl.points ≠ [] ∧ points.take cl.points.length = cl.points ∧
        (k = 0 ∨ ∃ d, done[k - 1]? = some d ∧ d < cl.issued) ∧
        (∀ j < cl.points.length, ∀ d, done[k + j]? = some d → cl.issued < d) ∧
        (2 ≤ cl.points.length → Eligible site cl.issued cl.points) := by
  unfold clearanceCalls
  rw [List.forall_mem_map]
  by_cases hm : cl.points = []
  · have h0 : issue (element aircraft current site done k cl points 0) ≠ 0 := by
      rw [ne_eq, issue_eq_zero]
      intro h
      have := h.2.1
      simp [element, hm] at this
    simp only [hm, ne_eq, not_true_eq_false, false_and, iff_false]
    intro h
    exact h0 (h 0 (by simp))
  have hlen : 0 < cl.points.length := List.length_pos_iff.mpr hm
  rw [show max 1 cl.points.length = cl.points.length by omega]
  simp only [List.mem_range]
  have step : (∀ j, j < cl.points.length →
        issue (element aircraft current site done k cl points j) = 0) ↔
      ∀ j, j < cl.points.length →
        points[j]? = some (cl.points.getD j nowhere) ∧
        (j = 0 → k = 0 ∨ ∃ d, done[k - 1]? = some d ∧ d < cl.issued) ∧
        (∀ d, done[k + j]? = some d → cl.issued < d) ∧
        (2 ≤ cl.points.length → ∃ a, site.approval = some a ∧ a < cl.issued) ∧
        (j ≠ 0 → (cl.points.getD (j - 1) nowhere).runway ≠ (cl.points.getD j nowhere).runway ∧
          ∃ d, site.distance (cl.points.getD (j - 1) nowhere) (cl.points.getD j nowhere) = some d ∧
            d ≤ 1300) :=
    forall_congr' fun j => ⟨fun h hj => (element_ok hj hpts hnamed hiss hdone happ hdist hcount).mp
      (h hj), fun h hj => (element_ok hj hpts hnamed hiss hdone happ hdist hcount).mpr (h hj)⟩
  rw [step]
  constructor
  · intro h
    refine ⟨hm, take_iff.mp fun j hj => (h j hj).1, (h 0 hlen).2.1 rfl,
      fun j hj => (h j hj).2.2.1, fun h2 => ⟨(h 0 hlen).2.2.2.1 h2, ?_⟩⟩
    exact (zip_tail (P := fun p q => p.runway ≠ q.runway ∧
      ∃ d, site.distance p q = some d ∧ d ≤ 1300)).mpr fun j hj hj0 => (h j hj).2.2.2.2 hj0
  · rintro ⟨-, htake, hprior, hown, helig⟩ j hj
    refine ⟨take_iff.mpr htake j hj, fun _ => hprior, hown j hj, fun h2 => (helig h2).1,
      fun hj0 => ?_⟩
    exact (zip_tail (P := fun p q => p.runway ≠ q.runway ∧
      ∃ d, site.distance p q = some d ∧ d ≤ 1300)).mp (helig (by omega)).2 j hj hj0

/-- The calls for a clearance log all return 0 exactly when the log meets the conditions of
3-7-2(c) as `Clears` states them, for values that fit in words. -/
theorem issueCalls_iff (aircraft current : UInt64) (site : Site) (done : List Nat) (k : Nat)
    (log : List Clearance) (points : List Point) (fits : Within site done k log points) :
    (∀ x ∈ issueCalls aircraft current site done k log points, issue x = 0) ↔
      Clears site done k log points := by
  induction log generalizing k points with
  | nil => simp [issueCalls, Clears]
  | cons cl rest ih =>
    have hm : k + cl.points.length < 2 ^ 64 := by
      have := fits.count
      rw [List.flatMap_cons, List.length_append] at this
      omega
    have here := clearance_ok (aircraft := aircraft) (current := current) fits.route
      (fits.named cl (.head _)) (fits.issued cl (.head _)) fits.done fits.approval fits.distance hm
    have later : Within site done (k + cl.points.length) rest (points.drop cl.points.length) :=
      ⟨fun p hp => fits.route p (List.mem_of_mem_drop hp),
        fun c hc => fits.named c (.tail _ hc), fun c hc => fits.issued c (.tail _ hc),
        fits.done, fits.approval, fits.distance,
        by have := fits.count; rw [List.flatMap_cons, List.length_append] at this; omega⟩
    simp only [issueCalls, List.forall_mem_append, Clears]
    rw [here, ih _ _ later]
    simp only [and_assoc]

theorem clears_prefix {site : Site} {done : List Nat} {k : Nat} {log : List Clearance}
    {points : List Point} (h : Clears site done k log points) :
    points.take (log.flatMap Clearance.points).length = log.flatMap Clearance.points := by
  induction log generalizing k points with
  | nil => simp
  | cons cl rest ih =>
    obtain ⟨-, htake, -, -, -, hrest⟩ := h
    have := ih hrest
    rw [List.flatMap_cons, List.length_append, List.take_add, htake, this]

/-- A complete log: the calls all return 0 and name as many crossings as the route has. -/
theorem cleared_iff (aircraft current : UInt64) (site : Site) (done : List Nat)
    (log : List Clearance) (points : List Point) (fits : Within site done 0 log points) :
    Cleared site done log points ↔
      (∀ x ∈ issueCalls aircraft current site done 0 log points, issue x = 0) ∧
        (log.flatMap Clearance.points).length = points.length := by
  rw [issueCalls_iff aircraft current site done 0 log points fits]
  constructor
  · rintro ⟨hflat, hc⟩
    exact ⟨hc, by rw [hflat]⟩
  · rintro ⟨hc, hlen⟩
    refine ⟨?_, hc⟩
    have := clears_prefix hc
    rw [hlen, List.take_length] at this
    exact this.symm

/-! ## Issuance and movement -/

/-- Each call names the visit of `aircraft` under `current` at the position of its crossing among
the route's crossings. -/
theorem element_identity (aircraft current : UInt64) (site : Site) (done : List Nat) (k : Nat)
    (cl : Clearance) (points : List Point) (j : Nat) :
    (element aircraft current site done k cl points j).holder = aircraft ∧
      (element aircraft current site done k cl points j).revision = current ∧
      (element aircraft current site done k cl points j).ordinal = (k + j).toUInt64 :=
  ⟨rfl, rfl, rfl⟩

/-- The time of issue of the clearance that names each crossing, in the order of the crossings. -/
def issueTimes (log : List Clearance) : List Nat :=
  log.flatMap fun cl => cl.points.map fun _ => cl.issued

/-- Every crossing that the log names completes, if at all, after the clearance that names it. -/
theorem clears_issued_before {site : Site} {done : List Nat} {k : Nat} {log : List Clearance}
    {points : List Point} (h : Clears site done k log points) :
    ∀ i t d, (issueTimes log)[i]? = some t → done[k + i]? = some d → t < d := by
  induction log generalizing k points with
  | nil => intro i t d ht; simp [issueTimes] at ht
  | cons cl rest ih =>
    obtain ⟨-, -, -, hown, -, hrest⟩ := h
    intro i t d ht hd
    simp only [issueTimes, List.flatMap_cons] at ht
    by_cases hi : i < cl.points.length
    · rw [List.getElem?_append_left (by simpa using hi)] at ht
      simp at ht
      obtain ⟨-, rfl⟩ := ht
      exact hown i hi d hd
    · rw [List.getElem?_append_right (by simpa using hi)] at ht
      simp only [List.length_map] at ht
      have := ih hrest (i - cl.points.length) t d ht
      rw [show k + cl.points.length + (i - cl.points.length) = k + i by omega] at this
      exact this hd

/-- The completion times of the crossing sightings, in order. -/
def crossingTimes (rs : List Record) : List Nat :=
  rs.filterMap fun | .moved s => if s.edge.crosses = none then none else some s.time | _ => none

theorem length_crossingTimes (rs : List Record) :
    (crossingTimes rs).length = (crossingGrants rs).length := by
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    cases x with
    | moved s =>
      by_cases hx : s.edge.crosses = none <;>
        simp [crossingTimes, crossingGrants, hx] at ih ⊢ <;> omega
    | _ => simpa [crossingTimes, crossingGrants] using ih

/-- Every call of a log that meets `Clears` names the visit of `aircraft` under `current` at its
crossing's position among the route's crossings, the point that it names is the route's crossing
there, and its clearance was issued before that crossing completed, if it has. -/
theorem mem_issueCalls {aircraft current : UInt64} {site : Site} {done : List Nat} {k : Nat}
    {log : List Clearance} {points : List Point} (fits : Within site done k log points)
    (h : Clears site done k log points) {x : Issue}
    (hx : x ∈ issueCalls aircraft current site done k log points) :
    x.holder = aircraft ∧ x.revision = current ∧ ∃ i, k + i < 2 ^ 64 ∧
      x.ordinal = (k + i).toUInt64 ∧
      points[i]? = some ⟨⟨⟨x.airport.toNat⟩, ⟨x.strip.toNat⟩⟩, ⟨x.point.toNat⟩⟩ ∧
      ∀ d, done[k + i]? = some d → x.issued.toNat < d := by
  induction log generalizing k points with
  | nil => simp [issueCalls] at hx
  | cons cl rest ih =>
    obtain ⟨hne, htake, -, hown, -, hrest⟩ := h
    have hm : k + cl.points.length < 2 ^ 64 := by
      have := fits.count
      rw [List.flatMap_cons, List.length_append] at this
      omega
    simp only [issueCalls, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [clearanceCalls, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hlen : 0 < cl.points.length := List.length_pos_iff.mpr hne
      have hj' : j < cl.points.length := by omega
      refine ⟨rfl, rfl, j, by omega, rfl, ?_, fun d hd => ?_⟩
      · have hq := getD_fits (fits.named cl (.head _)) j
        have hpt := take_iff.mpr htake j hj'
        rw [hpt]
        simp only [element]
        generalize cl.points.getD j nowhere = q at hq ⊢
        obtain ⟨h1, h2, h3⟩ := hq
        rw [word_toNat h1, word_toNat h2, word_toNat h3]
      · simp only [element]
        rw [word_toNat (fits.issued cl (.head _))]
        exact hown j hj' d hd
    · have later : Within site done (k + cl.points.length) rest (points.drop cl.points.length) :=
        ⟨fun p hp => fits.route p (List.mem_of_mem_drop hp),
          fun c hc => fits.named c (.tail _ hc), fun c hc => fits.issued c (.tail _ hc),
          fits.done, fits.approval, fits.distance,
          by have := fits.count; rw [List.flatMap_cons, List.length_append] at this; omega⟩
      obtain ⟨hh, hr, i, hi, ho, hp, ht⟩ := ih later hrest hx
      refine ⟨hh, hr, cl.points.length + i, by omega, by rw [ho, Nat.add_assoc], ?_, ?_⟩
      · rw [List.getElem?_drop] at hp
        exact hp
      · rw [← Nat.add_assoc]
        exact ht

/-- Movement and issuance linked by visit keys and time order, for a leg in progress or complete
under an admitted revision `r`.  The `i`-th crossing sighting after the revision used the grant of
the visit of the aircraft under `r` at position `i`, at the point of the `i`-th requirement of the
route.  Take as completion times the times of those sightings, which are the last `crossed` crossing
sightings of the stream (`crossed` is the words' count by `Demos.ATC.Taxi.feed_run`), and as the
route's crossings the points of the requirements, which the steps of `r` give and which the host
binds to the number of `r` (`Demos.ATC.Taxi.run_bound`).  Let the host pass the configuration's
aircraft and the number of `r` as the calls' `aircraft` and `current`.  If the issuance calls of a
clearance log all return 0, then the log meets `Clears`, and every call names exactly the visit key
and the point of the grant that the crossing at its position used, and was issued before that
crossing completed, when that crossing has been made.  The prefix of a stream before its first
deviation or evidence fault is such a leg when its revision number is not 0
(`Demos.ATC.Taxi.deviated_first`).  A crossing that the log does not name is outside these
conclusions: the host compares the number of named crossings with `crossed`. -/
theorem linked {c : Config} {rs : List Record} (h : (run c rs).status = .tracking)
    (hn : (run c rs).leg.number ≠ 0) :
    ∃ pre r post reqs, rs = pre ++ .revised r :: post ∧ r.leg = (run c rs).leg ∧
      Route c.airport c.graph r.start r.steps r.goal reqs ∧
      reqs.map Requirement.crossing = r.steps.filterMap Step.crossing ∧
      crossingGrants post = (r.leg.grants c reqs).take (crossingTimes post).length ∧
      (crossingTimes post).length = (run c rs).crossed ∧
      (crossingTimes post).length ≤ reqs.length ∧
      ∀ (site : Site) (log : List Clearance) (aircraft current : UInt64),
        aircraft.toNat = c.aircraft.key → current.toNat = r.number →
        Within site (crossingTimes post) 0 log (reqs.map fun q => q.crossing.point) →
        (∀ x ∈ issueCalls aircraft current site (crossingTimes post) 0 log
          (reqs.map fun q => q.crossing.point), issue x = 0) →
        Clears site (crossingTimes post) 0 log (reqs.map fun q => q.crossing.point) ∧
        (∀ (i t d : Nat), (issueTimes log)[i]? = some t → (crossingTimes post)[i]? = some d →
          t < d) ∧
        ∀ x ∈ issueCalls aircraft current site (crossingTimes post) 0 log
          (reqs.map fun q => q.crossing.point),
          (∀ g, (crossingGrants post)[x.ordinal.toNat]? = some g →
            g = .crossing ⟨⟨x.holder.toNat⟩, x.revision.toNat, x.ordinal.toNat⟩
              ⟨⟨⟨x.airport.toNat⟩, ⟨x.strip.toNat⟩⟩, ⟨x.point.toNat⟩⟩) ∧
          ∀ d, (crossingTimes post)[x.ordinal.toNat]? = some d → x.issued.toNat < d := by
  obtain ⟨l, n, due, t, hl⟩ := run_tracks h
  have hrun := tracks_run hl
  have hnum : l.number ≠ 0 := by rw [hrun] at hn; exact hn
  obtain ⟨-, -, leg⟩ := tracks_leg hl
  rcases leg with ⟨rfl, -, -⟩ | ⟨pre, r, post, reqs, hrs, hleg, -, -, -, route, -, hgr⟩
  · exact absurd rfl hnum
  subst hleg
  have hlenG : (crossingGrants post).length = r.leg.crossings n := by
    rw [hgr, List.length_take, Leg.length_grants]
    have hle : r.leg.crossings n ≤ reqs.length := by
      rw [← Leg.crossings_length route]
      simp only [Leg.crossings]
      exact List.Sublist.length_le (List.Sublist.filterMap _ (List.take_sublist_take_left
        (tracks_leg hl).1))
    omega
  have hlen : (crossingTimes post).length = r.leg.crossings n := by
    rw [length_crossingTimes, hlenG]
  rw [hrun]
  refine ⟨pre, r, post, reqs, hrs, rfl, route, crossings_eq route, ?_, ?_, ?_,
    fun site log aircraft current ha hc fits calls => ?_⟩
  · rw [hlen, hgr]
  · rw [hlen]; rfl
  · rw [hlen, ← Leg.crossings_length route]
    simp only [Leg.crossings]
    exact List.Sublist.length_le (List.Sublist.filterMap _ (List.take_sublist_take_left
      (tracks_leg hl).1))
  have hcl := (issueCalls_iff aircraft current site _ 0 log _ fits).mp calls
  refine ⟨hcl, fun i t d ht hd => clears_issued_before hcl i t d ht (by simpa using hd), ?_⟩
  intro x hx
  obtain ⟨hh, hr, i, hi, ho, hp, htime⟩ := mem_issueCalls fits hcl hx
  have hio : x.ordinal.toNat = i := by rw [ho, Nat.zero_add, word_toNat (by omega)]
  refine ⟨fun g hg => ?_, fun d hd => ?_⟩
  · rw [hio] at hg ⊢
    rw [hgr] at hg
    rw [List.getElem?_take] at hg
    split at hg
    · rw [Leg.grants, List.getElem?_mapIdx] at hg
      simp only [List.getElem?_map] at hp
      cases hq : reqs[i]? with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp hg
        simp only [Option.map_some, Option.some.injEq] at hp hg
        rw [← hg, hh, hr, ha, hc, hp]
        rfl
    · cases hg
  · rw [hio] at hd
    exact htime d (by simpa using hd)

end Demos.ATC.Taxi
