module

public import Demos.ATC.LaneProgress

@[expose] public section

/-! The lane decision on machine words.  The host keeps the waiting list and the four state words
and makes four kinds of call.  `pickStep` checks one listed request and carries the choice of a
proposal's fold, `currentBlocker` reports the segment's state, `grant` applies a proposal's final
choice, and `event` applies a closure, a reopening, an exit, a sighting, or a clear.  Each call
checks the whole word of every tag and flag before it decodes the words, refuses malformed words
with a code of its own and returns them unchanged, and otherwise computes the source functions of
`Demos/ATC/Lane.lean` on the decoded values.

| Word | Values |
|---|---|
| end | 0 for `a`, 1 for `b` |
| clearance | 0 none, 1 pushback, 2 entry |
| exit state | 0 unknown, 1 blocked, 2 free |
| flag | 0 false, 1 true |
| event tag | 0 close, 1 reopen, 2 exit, 3 sight, 4 clear |

| Code | Meaning |
|---|---|
| 0 | `pickStep`: eligible request; `currentBlocker`: free segment; `grant`: granted segment, |
| | the only reply that permits a vehicle to enter; `event`: applied event, or freed holder |
| 1, 2, 3 | segment closed, incursion, occupied |
| 4 to 10 | request without identity, entry clearance, position, qualification, priority, free |
| | exit, or fresh facts, in that order |
| 11 | free segment and no eligible request |
| 12, 13, 14, 15 | malformed request, choice, state, or event words |
| 16 | exit evidence that matches no holder | -/

namespace Demos.ATC.Lane

/-! ## Word encodings -/

def endWord : End → UInt64
  | .a => 0
  | .b => 1

def endOf (w : UInt64) : End := if w = 0 then .a else .b

def Clearance.word : Clearance → UInt64
  | .none => 0
  | .pushback => 1
  | .entry => 2

def clearanceOf (w : UInt64) : Clearance :=
  if w = 0 then .none else if w = 1 then .pushback else .entry

def Exit.word : Exit → UInt64
  | .unknown => 0
  | .blocked => 1
  | .free => 2

def exitOf (w : UInt64) : Exit := if w = 0 then .unknown else if w = 1 then .blocked else .free

def bit (b : Bool) : UInt64 := if b then 1 else 0

def Reason.code : Reason → UInt64
  | .ok => 0
  | .closed => 1
  | .intruded => 2
  | .occupied => 3
  | .identity => 4
  | .clearance => 5
  | .position => 6
  | .vehicle => 7
  | .priority => 8
  | .exit => 9
  | .stale => 10

/-- The state: closed flag, holder identity (0 when free), the holder's end, incursion flag. -/
structure StateWords where
  closed : UInt64
  holder : UInt64
  side : UInt64
  intruded : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A proposal's choice: the selected identity (0 for none) and its end. -/
structure ChoiceWords where
  id : UInt64
  side : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A listed request in the order of the fields of `Request`. -/
structure RequestWords where
  id : UInt64
  side : UInt64
  clearance : UInt64
  located : UInt64
  vehicle : UInt64
  ranked : UInt64
  exit : UInt64
  asOf : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- An event other than a proposal: its tag, and for an exit the identity and the end. -/
structure EventWords where
  tag : UInt64
  id : UInt64
  side : UInt64
  deriving DecidableEq, Repr, Inhabited

def stateOk (s : StateWords) : Bool := decide (s.closed ≤ 1 ∧ s.side ≤ 1 ∧ s.intruded ≤ 1)

def choiceOk (ch : ChoiceWords) : Bool := decide (ch.side ≤ 1)

def requestOk (x : RequestWords) : Bool :=
  decide (x.side ≤ 1 ∧ x.clearance ≤ 2 ∧ x.located ≤ 1 ∧ x.vehicle ≤ 1 ∧ x.ranked ≤ 1 ∧
    x.exit ≤ 2)

def eventOk (e : EventWords) : Bool :=
  decide (e.tag ≤ 4 ∧ e.side ≤ 1 ∧ (e.tag = 2 ∨ e.id = 0 ∧ e.side = 0))

def stateOf (s : StateWords) : State :=
  ⟨s.closed == 1, s.holder, endOf s.side, s.intruded == 1⟩

def encodeState (t : State) : StateWords :=
  ⟨bit t.closed, t.holder, endWord t.side, bit t.intruded⟩

def choiceOf (ch : ChoiceWords) : Choice := ⟨ch.id, endOf ch.side⟩

def encodeChoice (ch : Choice) : ChoiceWords := ⟨ch.id, endWord ch.side⟩

def requestOf (x : RequestWords) : Request :=
  ⟨x.id, endOf x.side, clearanceOf x.clearance, x.located == 1, x.vehicle == 1, x.ranked == 1,
    exitOf x.exit, x.asOf⟩

/-- The words of a request, which the host passes to `pickStep`. -/
def Request.words (x : Request) : RequestWords :=
  ⟨x.id, endWord x.side, x.clearance.word, bit x.located, bit x.vehicle, bit x.ranked, x.exit.word,
    x.asOf⟩

/-- The event that canonical event words denote. -/
def EventWords.decode (e : EventWords) : Event :=
  if e.tag = 0 then .close
  else if e.tag = 1 then .reopen
  else if e.tag = 2 then .exit e.id (endOf e.side)
  else if e.tag = 3 then .sight
  else .clear

/-- The words of an event that the host passes to `event`; a proposal has none. -/
def Event.words : Event → Option EventWords
  | .close => some ⟨0, 0, 0⟩
  | .reopen => some ⟨1, 0, 0⟩
  | .propose _ _ => none
  | .exit id side => some ⟨2, id, endWord side⟩
  | .sight => some ⟨3, 0, 0⟩
  | .clear => some ⟨4, 0, 0⟩

/-- The neutral words: the state of a segment entering service, and the choice at the start of
each proposal's fold. -/
def neutralState : StateWords := encodeState initial

def neutralChoice : ChoiceWords := ⟨0, 0⟩

/-! ## The calls -/

/-- An event other than a proposal, by its tag. -/
def update (t : State) (tag id side : UInt64) : State :=
  if tag = 0 then { t with closed := true }
  else if tag = 1 then { t with closed := false }
  else if tag = 2 then release t id (endOf side)
  else if tag = 3 then { t with intruded := true }
  else { t with intruded := false }

/-- One step of a proposal's fold: the request's reason code, and the choice. -/
def pickStep (c : Clock) (ch : ChoiceWords) (x : RequestWords) : ChoiceWords × UInt64 :=
  if choiceOk ch then
    if requestOk x then
      let r := requestOf x
      (encodeChoice (pick c (choiceOf ch) r), (reason c r).code)
    else (ch, 12)
  else (ch, 13)

/-- The segment's blocker code. -/
def currentBlocker (s : StateWords) : UInt64 :=
  if stateOk s then (blocker (stateOf s)).code else 14

/-- A proposal's grant update with its final choice. -/
def grant (s : StateWords) (ch : ChoiceWords) : StateWords × UInt64 :=
  if stateOk s then
    if choiceOk ch then
      let t := stateOf s
      let b := blocker t
      (encodeState (admit t (choiceOf ch)),
        if b = .ok then (if ch.id = 0 then 11 else 0) else b.code)
    else (s, 13)
  else (s, 14)

/-- An event update. -/
def event (s : StateWords) (e : EventWords) : StateWords × UInt64 :=
  if stateOk s then
    if eventOk e then
      let t := stateOf s
      let next := update t e.tag e.id e.side
      (encodeState next,
        if e.tag = 2 then (if t.holder = 0 then 16 else if next.holder = 0 then 0 else 16) else 0)
    else (s, 15)
  else (s, 14)

/-! ## Words and values -/

theorem le_one {w : UInt64} (h : w ≤ 1) : w = 0 ∨ w = 1 := by
  have h' := UInt64.le_iff_toNat_le.mp h
  have small : w.toNat = 0 ∨ w.toNat = 1 := by
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  rcases small with z | o
  · exact .inl (UInt64.toNat_inj.mp (z.trans rfl))
  · exact .inr (UInt64.toNat_inj.mp (o.trans rfl))

theorem le_two {w : UInt64} (h : w ≤ 2) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have h' := UInt64.le_iff_toNat_le.mp h
  have small : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 := by
    have : (2 : UInt64).toNat = 2 := rfl
    omega
  rcases small with z | o | t
  · exact .inl (UInt64.toNat_inj.mp (z.trans rfl))
  · exact .inr (.inl (UInt64.toNat_inj.mp (o.trans rfl)))
  · exact .inr (.inr (UInt64.toNat_inj.mp (t.trans rfl)))

theorem endOf_word (e : End) : endOf (endWord e) = e := by cases e <;> rfl

theorem word_endOf {w : UInt64} (h : w ≤ 1) : endWord (endOf w) = w := by
  rcases le_one h with rfl | rfl <;> rfl

theorem endWord_le (e : End) : endWord e ≤ 1 := by cases e <;> decide

theorem clearanceOf_word (c : Clearance) : clearanceOf c.word = c := by cases c <;> rfl

theorem word_clearanceOf {w : UInt64} (h : w ≤ 2) : (clearanceOf w).word = w := by
  rcases le_two h with rfl | rfl | rfl <;> rfl

theorem exitOf_word (e : Exit) : exitOf e.word = e := by cases e <;> rfl

theorem word_exitOf {w : UInt64} (h : w ≤ 2) : (exitOf w).word = w := by
  rcases le_two h with rfl | rfl | rfl <;> rfl

theorem bit_beq (b : Bool) : (bit b == 1) = b := by cases b <;> rfl

theorem bit_of {w : UInt64} (h : w ≤ 1) : bit (w == 1) = w := by
  rcases le_one h with rfl | rfl <;> rfl

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem stateOf_encode (t : State) : stateOf (encodeState t) = t := by
  rcases t with ⟨closed, holder, side, intruded⟩
  simp only [stateOf, encodeState, bit_beq, endOf_word]

theorem encode_stateOf {s : StateWords} (ok : stateOk s = true) : encodeState (stateOf s) = s := by
  rcases s with ⟨closed, holder, side, intruded⟩
  simp only [stateOk, decide_eq_true_eq] at ok
  simp only [stateOf, encodeState, bit_of ok.1, word_endOf ok.2.1, bit_of ok.2.2]

theorem stateOk_encode (t : State) : stateOk (encodeState t) = true :=
  decide_eq_true ⟨bit_le _, endWord_le _, bit_le _⟩

theorem choiceOf_encode (ch : Choice) : choiceOf (encodeChoice ch) = ch := by
  rcases ch with ⟨id, side⟩
  simp only [choiceOf, encodeChoice, endOf_word]

theorem encode_choiceOf {ch : ChoiceWords} (ok : choiceOk ch = true) :
    encodeChoice (choiceOf ch) = ch := by
  rcases ch with ⟨id, side⟩
  simp only [choiceOk, decide_eq_true_eq] at ok
  simp only [choiceOf, encodeChoice, word_endOf ok]

theorem choiceOk_encode (ch : Choice) : choiceOk (encodeChoice ch) = true :=
  decide_eq_true (endWord_le _)

theorem requestOf_words (x : Request) : requestOf x.words = x := by
  rcases x with ⟨id, side, clearance, located, vehicle, ranked, exit, asOf⟩
  simp only [requestOf, Request.words, endOf_word, clearanceOf_word, bit_beq, exitOf_word]

theorem words_requestOf {x : RequestWords} (ok : requestOk x = true) : (requestOf x).words = x := by
  rcases x with ⟨id, side, clearance, located, vehicle, ranked, exit, asOf⟩
  simp only [requestOk, decide_eq_true_eq] at ok
  obtain ⟨s, c, l, v, r, e⟩ := ok
  simp only [requestOf, Request.words, word_endOf s, word_clearanceOf c, bit_of l, bit_of v,
    bit_of r, word_exitOf e]

theorem requestOk_words (x : Request) : requestOk x.words = true := by
  refine decide_eq_true ⟨endWord_le _, ?_, bit_le _, bit_le _, bit_le _, ?_⟩
  · show x.clearance.word ≤ 2
    cases x.clearance <;> decide
  · show x.exit.word ≤ 2
    cases x.exit <;> decide

theorem event_words {e : Event} {w : EventWords} (h : e.words = some w) :
    eventOk w = true ∧ w.decode = e := by
  cases e with
  | propose => cases h
  | exit id side =>
    cases h
    refine ⟨decide_eq_true ⟨show (2 : UInt64) ≤ 4 by decide, endWord_le _, .inl rfl⟩, ?_⟩
    · simp only [EventWords.decode, endOf_word]
      rfl
  | close | reopen | sight | clear =>
    cases h
    exact ⟨by decide, rfl⟩

/-- `update` on the words of an event is the source step on that event. -/
theorem update_decode (t : State) (e : EventWords) :
    update t e.tag e.id e.side = step t e.decode := by
  unfold update EventWords.decode
  by_cases t0 : e.tag = 0
  · rw [ite_eq_left t0, ite_eq_left t0]
    rfl
  rw [ite_eq_right t0, ite_eq_right t0]
  by_cases t1 : e.tag = 1
  · rw [ite_eq_left t1, ite_eq_left t1]
    rfl
  rw [ite_eq_right t1, ite_eq_right t1]
  by_cases t2 : e.tag = 2
  · rw [ite_eq_left t2, ite_eq_left t2]
    rfl
  rw [ite_eq_right t2, ite_eq_right t2]
  by_cases t3 : e.tag = 3
  · rw [ite_eq_left t3, ite_eq_left t3]
    rfl
  rw [ite_eq_right t3, ite_eq_right t3]
  rfl

theorem reason_code_le (k : Reason) : k.code ≤ 10 := by cases k <;> decide

theorem reason_code_inj {k k' : Reason} (h : k.code = k'.code) : k = k' := by
  cases k <;> cases k' <;> first | rfl | exact absurd h (by decide)

/-! ## The calls on values -/

/-- On words that denote values, `pickStep` is the source `pick` and `reason`. -/
theorem pickStep_values (c : Clock) (ch : Choice) (x : Request) :
    pickStep c (encodeChoice ch) x.words = (encodeChoice (pick c ch x), (reason c x).code) := by
  unfold pickStep
  rw [ite_eq_left (choiceOk_encode ch), ite_eq_left (requestOk_words x), requestOf_words,
    choiceOf_encode]

theorem currentBlocker_values (t : State) : currentBlocker (encodeState t) = (blocker t).code := by
  unfold currentBlocker
  rw [ite_eq_left (stateOk_encode t), stateOf_encode]

/-- On words that denote values, `grant` is the source `admit`, with a reply of 0 for a grant, 11
for a free segment and an empty choice, and the blocker's code otherwise. -/
theorem grant_values (t : State) (ch : Choice) :
    grant (encodeState t) (encodeChoice ch) =
      (encodeState (admit t ch),
        if blocker t = .ok then (if ch.id = 0 then 11 else 0) else (blocker t).code) := by
  unfold grant
  rw [ite_eq_left (stateOk_encode t), ite_eq_left (choiceOk_encode ch), stateOf_encode,
    choiceOf_encode]
  rfl

/-- On the words of an event, `event` is the source step, with a reply of 0, or for an exit 0
exactly when it frees a holder and 16 otherwise. -/
theorem event_values (t : State) {e : Event} {w : EventWords} (h : e.words = some w) :
    event (encodeState t) w =
      (encodeState (step t e),
        if w.tag = 2 then (if t.holder = 0 then 16 else if (step t e).holder = 0 then 0 else 16)
        else 0) := by
  obtain ⟨ok, dec⟩ := event_words h
  unfold event
  rw [ite_eq_left (stateOk_encode t), ite_eq_left ok]
  simp only [stateOf_encode, update_decode t w, dec]

/-! ## Arbitrary words -/

/-- The results of `pickStep` on arbitrary words.  Malformed choice words give 13 and malformed
request words 12, with the choice returned as received.  Otherwise the reply is the code of the
first failed check of the request that the words denote, 0 exactly when that request is
eligible, and the choice becomes the request's identity and end exactly when it was empty and
the reply is 0. -/
structure PickRaw (c : Clock) (ch : ChoiceWords) (x : RequestWords) (out : ChoiceWords × UInt64) :
    Prop where
  badChoice : out.2 = 13 ↔ choiceOk ch = false
  badRequest : out.2 = 12 ↔ choiceOk ch = true ∧ requestOk x = false
  kept : 12 ≤ out.2 → out.1 = ch
  code : choiceOk ch = true → requestOk x = true → out.2 = (reason c (requestOf x)).code
  eligible : choiceOk ch = true → requestOk x = true → (out.2 = 0 ↔ Eligible c (requestOf x))
  explains : choiceOk ch = true → requestOk x = true → out.2 ≠ 0 →
    (reason c (requestOf x)).Explains c (requestOf x)
  choice : choiceOk ch = true → requestOk x = true →
    out.1 = if ch.id = 0 ∧ out.2 = 0 then ⟨x.id, x.side⟩ else ch

theorem pickStep_raw (c : Clock) (ch : ChoiceWords) (x : RequestWords) :
    PickRaw c ch x (pickStep c ch x) := by
  by_cases okc : choiceOk ch = true
  · by_cases okx : requestOk x = true
    · have out : pickStep c ch x =
          (encodeChoice (pick c (choiceOf ch) (requestOf x)), (reason c (requestOf x)).code) := by
        unfold pickStep
        rw [ite_eq_left okc, ite_eq_left okx]
      have le := reason_code_le (reason c (requestOf x))
      have zero : (reason c (requestOf x)).code = 0 ↔ reason c (requestOf x) = .ok :=
        ⟨fun h => reason_code_inj (h.trans rfl), fun h => by rw [h]; rfl⟩
      rw [out]
      refine ⟨?_, ?_, ?_, fun _ _ => rfl, fun _ _ => zero.trans (reason_ok _ _),
        fun _ _ ne => reason_explains _ _ fun h => ne (zero.mpr h), fun _ _ => ?_⟩
      · refine iff_of_false (fun h => ?_) (fun h => by rw [okc] at h; cases h)
        have h' : (reason c (requestOf x)).code = 13 := h
        rw [h'] at le
        exact absurd le (by decide)
      · refine iff_of_false (fun h => ?_) (fun h => by rw [okx] at h; cases h.2)
        have h' : (reason c (requestOf x)).code = 12 := h
        rw [h'] at le
        exact absurd le (by decide)
      · intro h
        have h' : 12 ≤ (reason c (requestOf x)).code := h
        exact absurd (Nat.le_trans (UInt64.le_iff_toNat_le.mp h') (UInt64.le_iff_toNat_le.mp le))
          (by decide)
      · show encodeChoice (pick c (choiceOf ch) (requestOf x)) = _
        unfold pick
        have idc : (choiceOf ch).id = ch.id := rfl
        rw [idc]
        by_cases z : ch.id = 0
        · rw [ite_eq_left z]
          by_cases ok : reason c (requestOf x) = .ok
          · rw [ite_eq_left ok, ite_eq_left ⟨z, zero.mpr ok⟩]
            simp only [encodeChoice, Request.choice, requestOf]
            rw [word_endOf (by simp only [requestOk, decide_eq_true_eq] at okx; exact okx.1)]
          · rw [ite_eq_right ok, ite_eq_right fun h => ok (zero.mp h.2)]
            exact encode_choiceOf okc
        · rw [ite_eq_right z, ite_eq_right fun h => z h.1]
          exact encode_choiceOf okc
    · have out : pickStep c ch x = (ch, 12) := by
        unfold pickStep
        rw [ite_eq_left okc, ite_eq_right okx]
      rw [out]
      have bad : requestOk x = false := by simpa using okx
      exact ⟨iff_of_false (show (12 : UInt64) ≠ 13 by decide) (by rw [okc]; nofun),
        iff_of_true rfl ⟨okc, bad⟩,
        fun _ => rfl, fun _ h => absurd h okx, fun _ h => absurd h okx, fun _ h => absurd h okx,
        fun _ h => absurd h okx⟩
  · have out : pickStep c ch x = (ch, 13) := by
      unfold pickStep
      rw [ite_eq_right okc]
    rw [out]
    have bad : choiceOk ch = false := by simpa using okc
    exact ⟨iff_of_true rfl bad, iff_of_false (show (13 : UInt64) ≠ 12 by decide) (fun h => okc h.1),
      fun _ => rfl,
      fun h => absurd h okc, fun h => absurd h okc, fun h => absurd h okc, fun h => absurd h okc⟩

/-- The blocker code of canonical state words. -/
theorem blocker_words {s : StateWords} (ok : stateOk s = true) :
    (blocker (stateOf s)).code =
      if s.closed = 1 then 1 else if s.intruded = 1 then 2 else if s.holder = 0 then 0 else 3 := by
  simp only [stateOk, decide_eq_true_eq] at ok
  rcases s with ⟨closed, holder, side, intruded⟩
  rcases le_one ok.1 with rfl | rfl <;> rcases le_one ok.2.2 with rfl | rfl <;>
    by_cases z : holder = 0 <;> simp [blocker, stateOf, Reason.code, z]

/-! Word-level statements of the calls on arbitrary words, without decoding. -/

/-- 14 for malformed state words, and otherwise 1 for a closed segment, 2 for an open segment with
an incursion, 3 for an open segment without one that has a holder, and 0 for a free segment. -/
def Raw.blocker (s : StateWords) : UInt64 :=
  if stateOk s then
    (if s.closed = 1 then 1 else if s.intruded = 1 then 2 else if s.holder = 0 then 0 else 3)
  else 14

/-- 14 for malformed state words and 13 for malformed choice words, with the state as received.
Otherwise the blocker code of a segment that refuses grants, 11 for a free segment and an empty
choice, and 0 for a free segment and a nonempty choice, which becomes the holder with its end. -/
def Raw.grant (s : StateWords) (ch : ChoiceWords) : StateWords × UInt64 :=
  if stateOk s then
    if choiceOk ch then
      if Raw.blocker s = 0 then
        (if ch.id = 0 then (s, 11) else ({ s with holder := ch.id, side := ch.side }, 0))
      else (s, Raw.blocker s)
    else (s, 13)
  else (s, 14)

/-- 14 for malformed state words and 15 for malformed event words, with the state as received.
Otherwise a closure sets the closed word, a reopening clears it, a sighting sets the incursion
word, a clear clears it, and an exit frees the holder with reply 0 exactly when the segment has a
holder, the identity is the holder's, and the end is the other end than the holder's, and
otherwise leaves the state with reply 16. -/
def Raw.event (s : StateWords) (e : EventWords) : StateWords × UInt64 :=
  if stateOk s then
    if eventOk e then
      if e.tag = 0 then ({ s with closed := 1 }, 0)
      else if e.tag = 1 then ({ s with closed := 0 }, 0)
      else if e.tag = 2 then
        (if s.holder ≠ 0 ∧ e.id = s.holder ∧ e.side ≠ s.side then ({ s with holder := 0 }, 0)
          else (s, 16))
      else if e.tag = 3 then ({ s with intruded := 1 }, 0)
      else ({ s with intruded := 0 }, 0)
    else (s, 15)
  else (s, 14)

theorem currentBlocker_raw (s : StateWords) : currentBlocker s = Raw.blocker s := by
  unfold Raw.blocker
  unfold currentBlocker
  by_cases ok : stateOk s = true
  · rw [ite_eq_left ok, ite_eq_left ok, blocker_words ok]
  · rw [ite_eq_right ok, ite_eq_right ok]

theorem grant_raw (s : StateWords) (ch : ChoiceWords) : grant s ch = Raw.grant s ch := by
  unfold Raw.grant
  rw [← currentBlocker_raw]
  unfold grant
  by_cases ok : stateOk s = true
  · rw [ite_eq_left ok, ite_eq_left ok]
    by_cases okc : choiceOk ch = true
    · rw [ite_eq_left okc, ite_eq_left okc]
      have code : currentBlocker s = (blocker (stateOf s)).code := by
        unfold currentBlocker
        rw [ite_eq_left ok]
      rw [code]
      by_cases free : blocker (stateOf s) = .ok
      · have zero : (blocker (stateOf s)).code = 0 := by rw [free]; rfl
        rw [ite_eq_left zero]
        show (encodeState (admit (stateOf s) (choiceOf ch)),
          if blocker (stateOf s) = .ok then (if ch.id = 0 then 11 else 0)
          else (blocker (stateOf s)).code) = _
        rw [ite_eq_left free]
        unfold admit
        have idc : (choiceOf ch).id = ch.id := rfl
        rw [idc]
        by_cases z : ch.id = 0
        · rw [ite_eq_left z, ite_eq_left z, ite_eq_left z, encode_stateOf ok]
        · rw [ite_eq_right z, ite_eq_right z, ite_eq_right z, ite_eq_left free]
          simp only [stateOk, decide_eq_true_eq] at ok
          simp only [choiceOk, decide_eq_true_eq] at okc
          simp only [encodeState, stateOf, choiceOf, word_endOf okc, bit_of ok.1, bit_of ok.2.2]
      · have nz : (blocker (stateOf s)).code ≠ 0 := fun h =>
          free (reason_code_inj (h.trans rfl))
        rw [ite_eq_right nz]
        show (encodeState (admit (stateOf s) (choiceOf ch)),
          if blocker (stateOf s) = .ok then (if ch.id = 0 then 11 else 0)
          else (blocker (stateOf s)).code) = _
        rw [ite_eq_right free, admit_blocked _ _ free, encode_stateOf ok]
    · rw [ite_eq_right okc, ite_eq_right okc]
  · rw [ite_eq_right ok, ite_eq_right ok]

theorem other_words {a b : UInt64} (ha : a ≤ 1) (hb : b ≤ 1) :
    endOf a = (endOf b).other ↔ a ≠ b := by
  rcases le_one ha with rfl | rfl <;> rcases le_one hb with rfl | rfl <;> decide

theorem event_raw (s : StateWords) (e : EventWords) : event s e = Raw.event s e := by
  unfold Raw.event
  unfold event
  by_cases ok : stateOk s = true
  · rw [ite_eq_left ok, ite_eq_left ok]
    by_cases oke : eventOk e = true
    · rw [ite_eq_left oke, ite_eq_left oke]
      simp only [stateOk, decide_eq_true_eq] at ok
      simp only [eventOk, decide_eq_true_eq] at oke
      rcases s with ⟨closed, holder, side, intruded⟩
      obtain ⟨tag, id, eside⟩ := e
      have back : ∀ (c i : Bool), encodeState ⟨c, holder, endOf side, i⟩ =
          ⟨bit c, holder, side, bit i⟩ := fun c i => by
        simp only [encodeState, word_endOf ok.2.1]
      show (encodeState (update ⟨closed == 1, holder, endOf side, intruded == 1⟩ tag id eside),
        if tag = 2 then (if holder = 0 then 16 else
          if (update ⟨closed == 1, holder, endOf side, intruded == 1⟩ tag id eside).holder = 0
          then 0 else 16) else 0) = _
      by_cases t0 : tag = 0
      · have n2 : tag ≠ 2 := by rw [t0]; decide
        rw [ite_eq_left t0]
        unfold update
        rw [ite_eq_left t0, ite_eq_right n2]
        show (encodeState ⟨true, holder, endOf side, intruded == 1⟩, (0 : UInt64)) = _
        rw [back, bit_of ok.2.2]
        rfl
      by_cases t1 : tag = 1
      · have n2 : tag ≠ 2 := by rw [t1]; decide
        rw [ite_eq_right t0, ite_eq_left t1]
        unfold update
        rw [ite_eq_right t0, ite_eq_left t1, ite_eq_right n2]
        show (encodeState ⟨false, holder, endOf side, intruded == 1⟩, (0 : UInt64)) = _
        rw [back, bit_of ok.2.2]
        rfl
      by_cases t2 : tag = 2
      · rw [ite_eq_right t0, ite_eq_right t1, ite_eq_left t2]
        have u : update ⟨closed == 1, holder, endOf side, intruded == 1⟩ tag id eside =
            release ⟨closed == 1, holder, endOf side, intruded == 1⟩ id (endOf eside) := by
          unfold update
          rw [ite_eq_right t0, ite_eq_right t1, ite_eq_left t2]
        rw [u, ite_eq_left t2]
        have far := other_words oke.2.1 ok.2.1
        by_cases m : holder ≠ 0 ∧ id = holder ∧ eside ≠ side
        · have r : release ⟨closed == 1, holder, endOf side, intruded == 1⟩ id (endOf eside) =
              ⟨closed == 1, 0, endOf side, intruded == 1⟩ := by
            unfold release
            rw [ite_eq_left (show id = holder ∧ endOf eside = (endOf side).other from
              ⟨m.2.1, far.mpr m.2.2⟩)]
          rw [r, ite_eq_right m.1, ite_eq_left m]
          show (encodeState ⟨closed == 1, 0, endOf side, intruded == 1⟩,
            if (0 : UInt64) = 0 then (0 : UInt64) else 16) = _
          rw [ite_eq_left rfl]
          simp only [encodeState, word_endOf ok.2.1, bit_of ok.1, bit_of ok.2.2]
        · rw [ite_eq_right m]
          by_cases z : holder = 0
          · rw [ite_eq_left z]
            unfold release
            by_cases r : id = holder ∧ endOf eside = (endOf side).other
            · rw [ite_eq_left (show id = holder ∧ endOf eside = (endOf side).other from r)]
              simp only [encodeState, word_endOf ok.2.1, bit_of ok.1, bit_of ok.2.2, z]
            · rw [ite_eq_right (show ¬ (id = holder ∧ endOf eside = (endOf side).other) from r)]
              rw [back, bit_of ok.1, bit_of ok.2.2]
          · have r : ¬ (id = holder ∧ endOf eside = (endOf side).other) :=
              fun ⟨hi, hs⟩ => m ⟨z, hi, far.mp hs⟩
            have kept : release ⟨closed == 1, holder, endOf side, intruded == 1⟩ id (endOf eside) =
                ⟨closed == 1, holder, endOf side, intruded == 1⟩ := by
              unfold release
              rw [ite_eq_right r]
            rw [kept, ite_eq_right z]
            show (encodeState ⟨closed == 1, holder, endOf side, intruded == 1⟩,
              if holder = 0 then (0 : UInt64) else 16) = _
            rw [ite_eq_right z, back, bit_of ok.1, bit_of ok.2.2]
      by_cases t3 : tag = 3
      · have n2 : tag ≠ 2 := by rw [t3]; decide
        rw [ite_eq_right t0, ite_eq_right t1, ite_eq_right t2, ite_eq_left t3]
        unfold update
        rw [ite_eq_right t0, ite_eq_right t1, ite_eq_right t2, ite_eq_left t3, ite_eq_right n2]
        show (encodeState ⟨closed == 1, holder, endOf side, true⟩, (0 : UInt64)) = _
        rw [back, bit_of ok.1]
        rfl
      · rw [ite_eq_right t0, ite_eq_right t1, ite_eq_right t2, ite_eq_right t3]
        unfold update
        rw [ite_eq_right t0, ite_eq_right t1, ite_eq_right t2, ite_eq_right t3, ite_eq_right t2]
        show (encodeState ⟨closed == 1, holder, endOf side, false⟩, (0 : UInt64)) = _
        rw [back, bit_of ok.1]
        rfl
    · rw [ite_eq_right oke, ite_eq_right oke]
  · rw [ite_eq_right ok, ite_eq_right ok]

end Demos.ATC.Lane
