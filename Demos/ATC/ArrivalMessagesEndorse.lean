module

public import Demos.ATC.ArrivalMessagesCases

@[expose] public section

/-! The customer's endorsement of the reply of `Demos.ATC.ArrivalMessages.host` for a required
wake turbulence advisory: the reply passes when the caution, the position, and the direction are
met (word 1) and the altitude is met (1) or not applicable (6) (`endorse`).  The endorsement
judges the delivery of the advisory's items.

`endorse_iff` states the rule against an independent policy (`Endorsed`): the trigger's judgment
of the encounter is met, so the advisory is required and a wholly inapplicable advisory never
passes; each of the caution, the position, and the direction was supplied by a transmission with
exactly the advisory's keys that no matching closure marker precedes (`Delivered`); and either the
controller's knowledge of the altitude is established and the altitude was so supplied, or the
knowledge is excluded.  Unknown or conflicting knowledge withholds, even when a transmission
stated the altitude.  `endorse_call` states the same of the actual reply of the compiled
`advisory` call.  The assumptions of `endorse_iff` and `endorse_call` are those of `host_spec`:
trigger words that `triggerOk` accepts, and knowledge and coverage words at most 3.  The policy
reads neither the coverage nor whether the history is closed, since a met or not applicable item
depends on neither; a matching closure marker matters only as the cut in `Delivered`. -/

namespace Demos.ATC.ArrivalMessages

open Demos.ATC.ArrivalDuty

/-- The endorsement of the four reply words: caution, position, and direction met, and altitude
met or not applicable. -/
def endorse (r : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  r.1 == 1 && r.2.1 == 1 && r.2.2.2 == 1 && (r.2.2.1 == 1 || r.2.2.1 == 6)

/-- A transmission with exactly the keys `k`, preceded by no closure marker of `k`, supplied the
item. -/
def Delivered (k : Keys) (es : List Event) (item : Contents → Fact) : Prop :=
  ∃ pre x post, es = pre ++ .transmission k x :: post ∧ Event.closure k ∉ pre ∧ item x = .yes

/-- The endorsement policy for the advisory with the keys `k` after the history `es`, under the
trigger `t` for the follower `f` behind the leader `l` and the controller's knowledge `known` of
the leader's altitude. -/
def Endorsed (f l : Demos.ATC.WakeClass) (t : Trigger) (k : Keys) (es : List Event)
    (known : Fact) : Prop :=
  Triggered f l t .met ∧ Delivered k es (·.caution) ∧ Delivered k es (·.position) ∧
    Delivered k es (·.direction) ∧
    ((known = .yes ∧ Delivered k es (·.altitude)) ∨ known = .no)

theorem delivered_iff (k : Keys) (es : List Event) (item : Contents → Fact) :
    (∃ x, Event.transmission k x ∈ beforeClosure k es ∧ item x = .yes) ↔ Delivered k es item := by
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨pre, post, eq, npre⟩ := mem_addressed_split.mp (mem_addressed.mpr hx)
    exact ⟨pre, x, post, eq, npre, e⟩
  · rintro ⟨pre, x, post, eq, npre, e⟩
    exact ⟨x, mem_addressed.mp (mem_addressed_split.mpr ⟨pre, post, eq, npre⟩), e⟩

/-- The endorsement of any four words whose items are judged as `host_spec` states, under the
trigger's judgment `jt` of the encounter. -/
theorem endorse_of_items (k : Keys) (es : List Event) {f l : Demos.ATC.WakeClass} {t : Trigger}
    {jt : Judgment} (ht : Triggered f l t jt) (unique : ∀ j, Triggered f l t j → j = jt)
    (known complete : Fact) (r : UInt64 × UInt64 × UInt64 × UInt64)
    (h : ∀ j : Judgment,
      let ms := addressed k es
      (r.1 = j.code ↔ ItemJudged jt.fact (ms.map (·.caution)) complete (closedFact k es) j) ∧
        (r.2.1 = j.code ↔ ItemJudged jt.fact (ms.map (·.position)) complete (closedFact k es) j) ∧
        (r.2.2.1 = j.code ↔ ItemJudged (jt.fact.and known) (ms.map (·.altitude)) complete
          (closedFact k es) j) ∧
        (r.2.2.2 = j.code ↔
          ItemJudged jt.fact (ms.map (·.direction)) complete (closedFact k es) j)) :
    endorse r = true ↔ Endorsed f l t k es known := by
  obtain ⟨c1, -, a1, d1⟩ := h .met
  obtain ⟨-, p1, -, -⟩ := h .met
  obtain ⟨-, -, a6, -⟩ := h .notApplicable
  have mc := (item_meaning k es jt.fact complete (·.caution)).1
  have mp := (item_meaning k es jt.fact complete (·.position)).1
  have md := (item_meaning k es jt.fact complete (·.direction)).1
  have ma := (item_meaning k es (jt.fact.and known) complete (·.altitude)).1
  have na := (item_meaning k es (jt.fact.and known) complete (·.altitude)).2.2.2
  have tm : Triggered f l t .met ↔ jt.fact = .yes := by
    constructor
    · intro m
      rw [← unique _ m]
      rfl
    · intro y
      have : jt = .met := by cases jt <;> simp_all [Judgment.fact]
      exact this ▸ ht
  have one : (1 : UInt64) = Judgment.met.code := rfl
  have six : (6 : UInt64) = Judgment.notApplicable.code := rfl
  simp only [endorse, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rw [one, six, c1, p1, d1, a1, a6, mc, mp, md, ma, na, Endorsed, tm, ← delivered_iff,
    ← delivered_iff, ← delivered_iff, ← delivered_iff]
  constructor
  · rintro ⟨⟨⟨⟨y, dc⟩, ⟨-, dp⟩⟩, ⟨-, dd⟩⟩, alt⟩
    refine ⟨y, dc, dp, dd, ?_⟩
    rw [y, show Fact.yes.and known = known by cases known <;> rfl] at alt
    rcases alt with ⟨ky, da⟩ | kn
    · exact .inl ⟨ky, da⟩
    · exact .inr kn
  · rintro ⟨y, dc, dp, dd, alt⟩
    refine ⟨⟨⟨⟨y, dc⟩, ⟨y, dp⟩⟩, ⟨y, dd⟩⟩, ?_⟩
    rw [y, show Fact.yes.and known = known by cases known <;> rfl]
    rcases alt with ⟨ky, da⟩ | kn
    · exact .inl ⟨ky, da⟩
    · exact .inr kn

theorem triggered_unique {t f l a b c : UInt64} (tok : Words.triggerOk t f l a b c = true)
    {jt : Judgment} (ht : Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt) :
    ∀ j, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) j → j = jt := by
  intro j hj
  have e1 := ((trigger_spec t f l a b c).2 tok j).mpr hj
  have e2 := ((trigger_spec t f l a b c).2 tok jt).mpr ht
  exact code_inj.mp (e1.symm.trans e2)

/-- The endorsement rule: for valid trigger, knowledge, and coverage words and every history, the
host's reply passes exactly when the policy `Endorsed` holds of the decoded trigger and
knowledge. -/
theorem endorse_iff (k : Keys) (es : List Event) {t f l a b c known complete : UInt64}
    (tok : Words.triggerOk t f l a b c = true) (hk : known ≤ 3) (hc : complete ≤ 3) :
    endorse (host k es t f l a b c known complete) = true ↔
      Endorsed (wakeOf f) (wakeOf l) (triggerOf t a b c) k es (Fact.ofWord known) := by
  obtain ⟨jt, ht, h⟩ := host_spec k es tok hk hc
  exact endorse_of_items k es ht (triggered_unique tok ht) _ _ _ h

open Wasm LeanExe.Pipeline Demos.ATC.ArrivalDuty.Words in
/-- The endorsement of the actual calls: the reply of the compiled `trigger` (entry 14) is the code
of the trigger's judgment, and the reply of the compiled `advisory` (entry 17) on it passes exactly
when `Endorsed` holds. -/
theorem endorse_call (env : HostEnv Unit) (store : Store Unit) (k : Keys) (es : List Event)
    {t f l a b c known complete : UInt64} (tok : triggerOk t f l a b c = true) (hk : known ≤ 3)
    (hc : complete ≤ 3) :
    ∃ jt : Judgment, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt ∧
      Returned compiled.module env store 14 [t, f, l, a, b, c] (One.words jt.code) ∧
      Answers compiled.module env store 17
        [jt.code, 1, 1, (aggregate k es).caution.word, (aggregate k es).position.word,
          (aggregate k es).altitude.word, (aggregate k es).direction.word, known, complete,
          (closedFact k es).word]
        Four.words fun out =>
          endorse out = true ↔
            Endorsed (wakeOf f) (wakeOf l) (triggerOf t a b c) k es (Fact.ofWord known) := by
  obtain ⟨jt, ht, ret, ans⟩ := message_calls env store k es t f l a b c known complete tok hk hc
  exact ⟨jt, ht, ret, ans.mono fun _ _ ⟨hs, out, hv, hp⟩ =>
    ⟨hs, out, hv, endorse_of_items k es ht (triggered_unique tok ht) _ _ out hp⟩⟩

#print axioms endorse_iff
#print axioms endorse_call

namespace Cases

/-! Examples on the advisory of `Demos.ATC.ArrivalMessages.Cases`: encounter 7, the follower 101
in visit 1, the leader 202 in visit 1, and the trigger of 3-10-3(b) for B behind A on the same
runway.  Knowledge words are 1 established, 2 excluded, 0 unknown, and 3 conflicting. -/

/-- With every item stated before the marker, the reply passes when the controller's knowledge of
the altitude is established (altitude met) or excluded (altitude not applicable), and withholds
when it is unknown (altitude 4) or conflicting (altitude 5).  With the altitude not stated, it
passes only when the knowledge is excluded. -/
theorem knowledge_values :
    let all := [tx k (msg .yes .yes .yes .yes), .closure k]
    let noAltitude := [tx k (msg .yes .yes .no .yes), .closure k]
    run all 1 1 = (1, 1, 1, 1) ∧ endorse (run all 1 1) = true ∧
      run all 2 1 = (1, 1, 6, 1) ∧ endorse (run all 2 1) = true ∧
      run all 0 1 = (1, 1, 4, 1) ∧ endorse (run all 0 1) = false ∧
      run all 3 1 = (1, 1, 5, 1) ∧ endorse (run all 3 1) = false ∧
      endorse (run noAltitude 1 1) = false ∧ endorse (run noAltitude 2 1) = true ∧
      endorse (run noAltitude 0 1) = false ∧ endorse (run noAltitude 3 1) = false := by
  decide +kernel

/-- A direction reported after the marker withholds the endorsement, and the same report before
it passes. -/
theorem late_report :
    endorse (run [tx k (msg .yes .yes .yes .no), .closure k, tx k (msg .no .no .no .yes)] 1 1) =
        false ∧
      endorse (run [tx k (msg .yes .yes .yes .no), tx k (msg .no .no .no .yes), .closure k] 1 1) =
        true := by
  decide +kernel

/-- The host's reply under the trigger of 3-10-3(b) for D behind C, which does not require the
advisory. -/
def runUnlisted (es : List Event) : UInt64 × UInt64 × UInt64 × UInt64 := host k es 1 4 3 1 0 0 1 1

/-- Under the trigger for D behind C, which does not require the advisory, every item answers 6
and the reply does not pass.  By `endorse_iff`, no reply passes under a trigger whose judgment is
not met, since `Endorsed` requires it. -/
theorem inapplicable :
    runUnlisted [tx k (msg .yes .yes .yes .yes), .closure k] = (6, 6, 6, 6) ∧
      endorse (runUnlisted [tx k (msg .yes .yes .yes .yes), .closure k]) = false := by
  decide +kernel

/-- The conditional of `required_delivered` holds for unknown knowledge with the altitude stated,
since it requires the altitude only under established knowledge, while the endorsement withholds:
that conditional alone does not justify endorsement. -/
theorem conditional_not_enough :
    let r := run [tx k (msg .yes .yes .yes .yes), .closure k] 0 1
    (r.1 = 1 ∧ r.2.1 = 1 ∧ r.2.2.2 = 1 ∧ (Fact.ofWord 0 = .yes → r.2.2.1 = 1)) ∧
      endorse r = false := by
  decide +kernel

/-- The policy through `endorse_iff`: the split history with established knowledge is endorsed,
and with unknown knowledge it is not. -/
theorem policy_examples :
    let es := [tx k (msg .yes .yes .no .no), tx k (msg .no .no .yes .yes), .closure k]
    Endorsed (wakeOf 2) (wakeOf 1) (triggerOf 1 1 0 0) k es (Fact.ofWord 1) ∧
      ¬Endorsed (wakeOf 2) (wakeOf 1) (triggerOf 1 1 0 0) k es (Fact.ofWord 0) := by
  intro es
  refine ⟨(endorse_iff k es (known := 1) (complete := 1) (by decide) (by decide)
    (by decide)).mp (by decide +kernel), fun h => ?_⟩
  have := (endorse_iff k es (known := 0) (complete := 1) (by decide) (by decide) (by decide)).mpr h
  revert this
  decide +kernel

end Cases

end Demos.ATC.ArrivalMessages
