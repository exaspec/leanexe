module

public import Demos.ATC.ConvoyWords
public import Demos.ATC.ConvoyProof

@[expose] public section

/-! The word functions against the typed monitor.  A runway is the pair of words of its airport
and strip (`runwayOf`), a word state stands for the typed state `State.toMember`, and a word event
(`Event`) stands for the fact `Event.fact`.  `advance_event` equates one word step with the typed
step for every event and every state.  Every unrefused call has an event that its words encode
(`event_of_tagOk`), and every valid state is closed under the step. -/

namespace Demos.ATC.Convoy.Words

open Demos.ATC.Convoy

def runwayOf (a s : UInt64) : Runway := ⟨⟨a.toNat⟩, ⟨s.toNat⟩⟩

theorem runwayOf_inj {a s a' s' : UInt64} : runwayOf a s = runwayOf a' s' ↔ a = a' ∧ s = s' := by
  constructor
  · intro h
    simp only [runwayOf, Runway.mk.injEq, Id.mk.injEq] at h
    exact ⟨UInt64.toNat_inj.mp h.1, UInt64.toNat_inj.mp h.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem noRunway_eq : noRunway = runwayOf 0 0 := rfl

def State.toMember (w : State) : Member :=
  ⟨⟨w.duty.opened, w.duty.entered, w.duty.clear, w.duty.completed, w.duty.cancelled,
      w.duty.acknowledged, w.duty.stopped, w.duty.reported⟩,
    w.duty.occupied, w.duty.site, w.authority.inArea, w.authority.radio, w.authority.working,
    w.authority.covered, runwayOf w.coverAirport w.coverStrip, w.authority.closed,
    w.authority.transit, w.authority.agreement, w.authority.areaAgreement, w.authority.prior,
    w.authority.conflict, w.authority.premature, w.authority.areaConflict, w.duty.crossed,
    w.duty.malformed⟩

/-- A fact whose runways are word pairs. -/
inductive Event where
  | cross (a s : UInt64) | readback | cancel | acknowledge | stopCall | emergencyCall
  | work (a s : UInt64) | workEnd (a s : UInt64) | cover (a s : UInt64) | restrict
  | closed (a s : UInt64) | reopened (a s : UInt64) | loa (a s : UInt64) | rsaLoa (a s : UInt64)
  | radio | radioLost | prior | proposed
  | entered | clear | stopShort | rsaEnter | rsaExit | siteActive | siteClosed
  | completionReport | stopReport
  deriving DecidableEq, Repr

def Event.fact : Event → Fact
  | .cross a s => .cross (runwayOf a s) | .readback => .readback | .cancel => .cancel
  | .acknowledge => .acknowledge | .stopCall => .stopCall | .emergencyCall => .emergencyCall
  | .work a s => .work (runwayOf a s) | .workEnd a s => .workEnd (runwayOf a s)
  | .cover a s => .cover (runwayOf a s) | .restrict => .restrict
  | .closed a s => .closed (runwayOf a s) | .reopened a s => .reopened (runwayOf a s)
  | .loa a s => .loa (runwayOf a s) | .rsaLoa a s => .rsaLoa (runwayOf a s)
  | .radio => .radio | .radioLost => .radioLost | .prior => .prior | .proposed => .proposed
  | .entered => .entered | .clear => .clear | .stopShort => .stopShort | .rsaEnter => .rsaEnter
  | .rsaExit => .rsaExit | .siteActive => .siteActive | .siteClosed => .siteClosed
  | .completionReport => .completionReport | .stopReport => .stopReport

/-- The tag of each event at the interface. -/
def Event.tag : Event → UInt64
  | .cross .. => 1 | .readback => 2 | .cancel => 3 | .acknowledge => 4 | .stopCall => 5
  | .emergencyCall => 6 | .work .. => 7 | .workEnd .. => 8 | .cover .. => 9 | .restrict => 10
  | .closed .. => 11 | .reopened .. => 12 | .loa .. => 13 | .rsaLoa .. => 14 | .radio => 15
  | .radioLost => 16 | .prior => 17 | .proposed => 18 | .entered => 19 | .clear => 20
  | .stopShort => 21 | .rsaEnter => 22 | .rsaExit => 23 | .siteActive => 24
  | .siteClosed => 25 | .completionReport => 26 | .stopReport => 27

/-- The runway words of an event, two zeros when it names no runway. -/
def Event.runway : Event → UInt64 × UInt64
  | .cross a s | .work a s | .workEnd a s | .cover a s | .closed a s | .reopened a s | .loa a s
  | .rsaLoa a s => (a, s)
  | _ => (0, 0)

theorem tagOk_event (e : Event) : tagOk e.tag e.runway.1 e.runway.2 = true := by
  cases e <;> simp [tagOk, takesRunway, Event.tag, Event.runway]

theorem tag_cases {t : UInt64} (lo : 1 ≤ t) (hi : t ≤ 27) :
    t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨
      t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
      t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 := by
  have all : ∀ n : Fin 28, 1 ≤ n.val → let w := UInt64.ofNat n
      w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨
        w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19 ∨
        w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 := by
    decide +kernel
  have small : t.toNat < 28 := by
    rw [UInt64.le_iff_toNat_le] at hi
    exact Nat.lt_succ_of_le hi
  have pos : 1 ≤ t.toNat := by
    rw [UInt64.le_iff_toNat_le] at lo
    exact lo
  simpa using all ⟨t.toNat, small⟩ pos

/-- Every unrefused triple of tag and runway words is the tag and runway words of an event. -/
theorem event_of_tagOk {t a s : UInt64} (h : tagOk t a s = true) :
    ∃ e : Event, e.tag = t ∧ e.runway = (a, s) := by
  simp only [tagOk, takesRunway, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨lo, hi⟩, rest⟩ := h
  rcases tag_cases lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
      | exact ⟨.cross a s, rfl, rfl⟩ | exact ⟨.work a s, rfl, rfl⟩ | exact ⟨.workEnd a s, rfl, rfl⟩
      | exact ⟨.cover a s, rfl, rfl⟩ | exact ⟨.closed a s, rfl, rfl⟩
      | exact ⟨.reopened a s, rfl, rfl⟩ | exact ⟨.loa a s, rfl, rfl⟩
      | exact ⟨.rsaLoa a s, rfl, rfl⟩
      | (have z : a = 0 ∧ s = 0 := by simpa using rest
         obtain ⟨rfl, rfl⟩ := z
         first
           | exact ⟨.readback, rfl, rfl⟩ | exact ⟨.cancel, rfl, rfl⟩
           | exact ⟨.acknowledge, rfl, rfl⟩ | exact ⟨.stopCall, rfl, rfl⟩
           | exact ⟨.emergencyCall, rfl, rfl⟩ | exact ⟨.restrict, rfl, rfl⟩
           | exact ⟨.radio, rfl, rfl⟩ | exact ⟨.radioLost, rfl, rfl⟩ | exact ⟨.prior, rfl, rfl⟩
           | exact ⟨.proposed, rfl, rfl⟩ | exact ⟨.entered, rfl, rfl⟩ | exact ⟨.clear, rfl, rfl⟩
           | exact ⟨.stopShort, rfl, rfl⟩ | exact ⟨.rsaEnter, rfl, rfl⟩
           | exact ⟨.rsaExit, rfl, rfl⟩ | exact ⟨.siteActive, rfl, rfl⟩
           | exact ⟨.siteClosed, rfl, rfl⟩ | exact ⟨.completionReport, rfl, rfl⟩
           | exact ⟨.stopReport, rfl, rfl⟩)

/-! ## Words of a state -/

theorem duty_spec (d : Duty) : unpackDuty (packDuty d) = d ∧ packDuty d < 4096 := by
  have all : ∀ a b c e f g h i j k l m : Bool,
      let t : Duty := ⟨a, b, c, e, f, g, h, i, j, k, l, m⟩
      unpackDuty (packDuty t) = t ∧ packDuty t < 4096 := by decide +kernel
  exact all _ _ _ _ _ _ _ _ _ _ _ _

theorem authority_spec (x : Authority) :
    unpackAuthority (packAuthority x) = x ∧ packAuthority x < 4096 := by
  have all : ∀ a b c e f g h i j k l m : Bool,
      let t : Authority := ⟨a, b, c, e, f, g, h, i, j, k, l, m⟩
      unpackAuthority (packAuthority t) = t ∧ packAuthority t < 4096 := by decide +kernel
  exact all _ _ _ _ _ _ _ _ _ _ _ _

theorem small_of_lt {x : UInt64} (h : x < 4096) : x.toNat < 4096 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  exact h

/-- A word below 4096, from a check of its lower and upper halves, each of 2048 words, since one
check of 4096 words exceeds the kernel's recursion depth. -/
theorem below_4096 {P : UInt64 → Prop} (lower : ∀ n : Fin 2048, P (UInt64.ofNat n))
    (upper : ∀ n : Fin 2048, P (UInt64.ofNat (n + 2048))) {x : UInt64} (h : x < 4096) : P x := by
  have hx := small_of_lt h
  by_cases low : x.toNat < 2048
  · simpa using lower ⟨x.toNat, low⟩
  · have := upper ⟨x.toNat - 2048, by omega⟩
    have eq : x.toNat - 2048 + 2048 = x.toNat := by omega
    simpa [eq] using this

theorem duty_unpack {x : UInt64} (h : x < 4096) : packDuty (unpackDuty x) = x := by
  apply below_4096 (P := fun x => packDuty (unpackDuty x) = x) _ _ h
  · decide +kernel
  · decide +kernel

theorem authority_unpack {x : UInt64} (h : x < 4096) : packAuthority (unpackAuthority x) = x := by
  apply below_4096 (P := fun x => packAuthority (unpackAuthority x) = x) _ _ h
  · decide +kernel
  · decide +kernel

/-- The covering runway words are 0 unless coverage is in force. -/
def State.Canon (w : State) : Prop :=
  w.authority.covered = false → w.coverAirport = 0 ∧ w.coverStrip = 0

/-- The four words of a state. -/
def State.words (w : State) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (packDuty w.duty, packAuthority w.authority, w.coverAirport, w.coverStrip)

theorem valid_words {w : State} (c : w.Canon) :
    valid (packDuty w.duty) (packAuthority w.authority) w.coverAirport w.coverStrip = true := by
  obtain ⟨d1, d2⟩ := duty_spec w.duty
  obtain ⟨a1, a2⟩ := authority_spec w.authority
  simp only [valid, d2, a2, a1, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  cases h : w.authority.covered
  · exact .inr (c h)
  · exact .inl rfl

theorem unpack_words (w : State) :
    unpack (packDuty w.duty) (packAuthority w.authority) w.coverAirport w.coverStrip = w := by
  simp [unpack, (duty_spec _).1, (authority_spec _).1]

/-- Valid words are exactly the words of a canonical state. -/
theorem valid_iff {d x a s : UInt64} :
    valid d x a s = true ↔ ∃ w : State, w.Canon ∧ w.words = (d, x, a, s) := by
  constructor
  · intro h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, hx⟩, hc⟩ := h
    refine ⟨unpack d x a s, fun nc => ?_, ?_⟩
    · rcases hc with hc | hc
      · simp [unpack] at nc
        rw [hc] at nc
        cases nc
      · exact hc
    · simp [State.words, unpack, duty_unpack hd, authority_unpack hx]
  · rintro ⟨w, c, eq⟩
    simp only [State.words, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    exact valid_words c

/-! ## One step -/

variable {κ : Type}

/-- The word step on a word event is the typed step on its fact, for every state. -/
theorem advance_event (b : Binding κ) {ra rs : UInt64} (hb : b.runway = runwayOf ra rs)
    (w : State) (e : Event) :
    (advance ra rs b.predecessor w e.tag e.runway.1 e.runway.2).toMember =
      step b w.toMember e.fact := by
  cases e
  all_goals dsimp only [Event.tag, Event.runway, Event.fact]
  all_goals
    simp (config := { decide := true }) only [advance, step, stepIssued, State.toMember, hb,
      runwayOf_inj, Issued.next, openDuty, authorized, Member.authorized, ite_true, ite_false,
      beq_iff_eq, Bool.and_eq_true]
  case workEnd a s =>
    have key : ((w.authority.covered = true ∧ a = w.coverAirport) ∧ s = w.coverStrip) ↔
        (w.authority.covered = true ∧ a = w.coverAirport ∧ s = w.coverStrip) := and_assoc
    simp only [key]
    by_cases c : w.authority.covered = true ∧ a = w.coverAirport ∧ s = w.coverStrip
    · obtain ⟨c0, rfl, rfl⟩ := c
      by_cases h : w.coverAirport = ra ∧ w.coverStrip = rs <;> simp [c0, h, noRunway_eq]
    · simp only [c, ite_false]
      by_cases h : a = ra ∧ s = rs <;> simp [h]
  all_goals first
    | rfl
    | (rename_i a s
       by_cases h : a = ra ∧ s = rs <;> simp [h])
    | simp

theorem canon_advance {ra rs : UInt64} {p : Bool} {w : State} (c : w.Canon) (e : Event) :
    (advance ra rs p w e.tag e.runway.1 e.runway.2).Canon := by
  unfold State.Canon at *
  cases e
  all_goals dsimp only [Event.tag, Event.runway]
  all_goals
    simp (config := { decide := true }) only [advance, ite_true, ite_false, beq_iff_eq,
      Bool.and_eq_true]
  all_goals (repeat' split) <;> simp_all

/-! ## Calls -/

/-- The words of one visit's binding: its key, the airport and strip of its runway, and 1 when
its route had a previous runway. -/
structure Visit where
  key : UInt64
  airport : UInt64
  strip : UInt64
  previous : UInt64
  deriving DecidableEq, Repr

/-- A typed binding that the words of a visit stand for. -/
def Matches (b : Binding UInt64) (v : Visit) : Prop :=
  b.visit.key = v.key ∧ b.runway = runwayOf v.airport v.strip ∧ b.predecessor = (v.previous == 1)

/-- An input of a stream: the key of the visit that it concerns and its event. -/
structure Input where
  subject : UInt64
  event : Event
  deriving DecidableEq, Repr

def Input.typed (i : Input) : Convoy.Input UInt64 := ⟨i.subject, i.event.fact⟩

abbrev Words := UInt64 × UInt64 × UInt64 × UInt64

/-- The five results of an `observe` call for the visit `v` on the state words `w`. -/
def call (v : Visit) (w : Words) (i : Input) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  observe v.key v.airport v.strip v.previous w.1 w.2.1 w.2.2.1 w.2.2.2 i.subject i.event.tag
    i.event.runway.1 i.event.runway.2

def callWords (v : Visit) (w : Words) (i : Input) : Words :=
  let o := call v w i
  (o.1, o.2.1, o.2.2.1, o.2.2.2.1)

/-- The state words after the calls of the visit `v` for the stream `h` from four zeros. -/
def wordTrace (v : Visit) (h : List Input) : Words := h.foldl (callWords v) (0, 0, 0, 0)

def State.initial : State :=
  ⟨⟨false, false, false, false, false, false, false, false, false, false, false, false⟩,
    ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩, 0, 0⟩

theorem initial_words : State.initial.words = (0, 0, 0, 0) := by decide

theorem initial_member : State.initial.toMember = {} := rfl

theorem initial_canon : State.initial.Canon := fun _ => ⟨rfl, rfl⟩

/-- An `observe` call on the words of a canonical state, with a valid previous-runway word, for
the words of an event. -/
theorem call_event {w : State} (c : w.Canon) (v : Visit) (hp : v.previous ≤ 1) (i : Input) :
    call v w.words i =
      if i.subject = v.key then
        let t := advance v.airport v.strip (v.previous == 1) w i.event.tag i.event.runway.1
          i.event.runway.2
        (packDuty t.duty, packAuthority t.authority, t.coverAirport, t.coverStrip,
          if t.duty.malformed then 3 else 1)
      else (packDuty w.duty, packAuthority w.authority, w.coverAirport, w.coverStrip, 2) := by
  have np : ¬v.previous > 1 := UInt64.not_lt.mpr hp
  have ok := tagOk_event i.event
  by_cases eq : i.subject = v.key
  · simp [call, observe, State.words, np, valid_words c, ok, eq, unpack_words]
  · simp [call, observe, State.words, np, valid_words c, ok, eq]

/-- The calls of a visit for any stream reach the words of a canonical state that stands for the
typed monitor's state after the same stream. -/
theorem wordTrace_spec (v : Visit) (hp : v.previous ≤ 1) (b : Binding UInt64) (m : Matches b v)
    (h : List Input) :
    ∃ w : State, w.Canon ∧ wordTrace v h = w.words ∧
      w.toMember = trace b (h.map Input.typed) := by
  obtain ⟨mk, mr, mp⟩ := m
  induction h using Issued.concat_induction with
  | nil => exact ⟨State.initial, initial_canon, initial_words.symm, initial_member⟩
  | concat h i ih =>
    obtain ⟨w, c, eq, tm⟩ := ih
    have step_words : wordTrace v (h ++ [i]) = callWords v (wordTrace v h) i := List.foldl_append
    have typed : trace b ((h ++ [i]).map Input.typed) =
        Convoy.observe b (trace b (h.map Input.typed)) i.typed := by
      simp [trace, List.foldl_append]
    rw [step_words, eq, typed, ← tm]
    by_cases same : i.subject = v.key
    · let t := advance v.airport v.strip (v.previous == 1) w i.event.tag i.event.runway.1
        i.event.runway.2
      refine ⟨t, canon_advance c i.event, ?_, ?_⟩
      · simp only [callWords]
        rw [call_event c v hp]
        simp [same, t, State.words]
      · have adv := advance_event b mr w i.event
        rw [mp] at adv
        simp only [Convoy.observe, Input.typed, mk, same, ite_true]
        exact adv
    · refine ⟨w, c, ?_, ?_⟩
      · simp only [callWords]
        rw [call_event c v hp]
        simp [same, State.words]
      · simp [Convoy.observe, Input.typed, mk, same]

end Demos.ATC.Convoy.Words
