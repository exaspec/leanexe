module

public import Demos.ATC.FacilityPlanWords

@[expose] public section

/-! Every export on every word: the reply is the identity word and, for each finding, the
`verdict` of the word ranges and of the finding's predicate at the propositions `Holds w` and the
natural numbers `w.toNat` of its words. -/

namespace Demos.ATC.FacilityPlan

theorem flag_iff (w : UInt64) : flag w = true ↔ Holds w := by
  simp [flag, Holds, ← UInt64.toNat_inj]

theorem flag_false (w : UInt64) : flag w = false ↔ ¬ Holds w := by
  rw [← flag_iff]
  cases flag w <;> simp

theorem bit_iff (w : UInt64) : bit w = true ↔ Bit w := by
  simp [bit, Bit, UInt64.le_iff_toNat_le]

theorem tag_iff (w lo hi : UInt64) : tag w lo hi = true ↔ Within w lo.toNat hi.toNat := by
  simp [tag, Within, UInt64.le_iff_toNat_le]

theorem imp_iff (a b : Bool) : imp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [imp]

theorem toNat_one (w : UInt64) : w.toNat = 1 ↔ w = 1 := by
  rw [← UInt64.toNat_inj]
  rfl

theorem toNat_two (w : UInt64) : w.toNat = 2 ↔ w = 2 := by
  rw [← UInt64.toNat_inj]
  rfl

theorem codeOf_verdict (v b : Bool) : codeOf v b = verdict (v = true) (b = true) := by
  cases v <;> cases b <;> rfl

theorem nonvisibility_spec (id covered coordinated issued : UInt64) :
    nonvisibility id covered coordinated issued =
      let V := Bit covered ∧ Bit coordinated ∧ Bit issued
      ⟨id, verdict V (NonvisibilityCoordination (Holds covered) (Holds coordinated)),
        verdict V (NonvisibilityLetter (Holds covered) (Holds issued))⟩ := by
  simp [nonvisibility, NonvisibilityCoordination, NonvisibilityLetter, codeOf_verdict, flag_iff,
    bit_iff, imp_iff, and_assoc]

theorem selection_spec (id selector delegation affected coordinated competing windFirst compliant :
    UInt64) :
    selection id selector delegation affected coordinated competing windFirst compliant =
      let V := Within selector 1 3 ∧ Bit delegation ∧ Bit affected ∧ Bit coordinated ∧
        Bit competing ∧ Bit windFirst ∧ Bit compliant
      ⟨id, verdict V (Selector selector.toNat (Holds delegation)),
        verdict V (AffectedCoordination (Holds affected) (Holds coordinated)),
        verdict V (WindPreference (Holds competing) (Holds windFirst)),
        verdict V (Compliance (Holds compliant))⟩ := by
  simp [selection, Selector, AffectedCoordination, WindPreference, Compliance, codeOf_verdict,
    flag_iff, bit_iff, tag_iff, imp_iff, toNat_one, toNat_two, and_assoc]

theorem factor_spec (id item known considered : UInt64) :
    factor id item known considered =
      let V := Within item 1 7 ∧ Bit known ∧ Bit considered
      ⟨id, verdict V (Factor (Holds known) (Holds considered))⟩ := by
  simp [factor, Factor, codeOf_verdict, flag_iff, bit_iff, tag_iff, imp_iff, and_assoc]

theorem authority_spec (id actor : UInt64) :
    authority id actor =
      let V := Within actor 0 5
      ⟨id, verdict V (Authorized actor.toNat)⟩ := by
  simp [authority, Authorized, codeOf_verdict, tag_iff, toNat_one, toNat_two]

theorem opening_spec (id party authority responsibility procedures checklist named aids mandatory :
    UInt64) :
    opening id party authority responsibility procedures checklist named aids mandatory =
      let V := Within party 0 5 ∧ Bit authority ∧ Bit responsibility ∧ Bit procedures ∧
        Bit checklist ∧ Bit named ∧ Bit aids ∧ Bit mandatory
      ⟨id, verdict V (Agreement party.toNat (Holds authority) (Holds responsibility) (Holds
          procedures)),
        verdict V (Checklist (Holds checklist) (Holds named)),
        verdict V (MemoryAids (Holds aids) (Holds mandatory))⟩ := by
  simp [opening, Agreement, Checklist, MemoryAids, codeOf_verdict, flag_iff, bit_iff, tag_iff,
    toNat_one, toNat_two, Authorized, and_assoc]

theorem suggestion_spec (id item relevant included : UInt64) :
    suggestion id item relevant included =
      let V := Within item 1 12 ∧ Bit relevant ∧ Bit included
      ⟨id, verdict V (Suggested (Holds relevant) (Holds included))⟩ := by
  simp [suggestion, Suggested, codeOf_verdict, flag_iff, bit_iff, tag_iff, imp_iff, and_assoc]

theorem report_spec (id airport runway number action airport' runway' number' action' : UInt64) :
    report id airport runway number action airport' runway' number' action' =
      let V := Within action 1 2 ∧ Within action' 1 2
      ⟨id, verdict V (Matches ⟨airport.toNat, runway.toNat, number.toNat, action.toNat⟩
          ⟨airport'.toNat, runway'.toNat, number'.toNat, action'.toNat⟩)⟩ := by
  simp [report, Matches, codeOf_verdict, tag_iff, UInt64.toNat_inj, and_assoc]

theorem waiver_spec (id waived manager automated backup directive clear alternatives : UInt64) :
    waiver id waived manager automated backup directive clear alternatives =
      let V := Bit waived ∧ Bit manager ∧ Bit automated ∧ Bit backup ∧ Bit directive ∧ Bit clear ∧
        Bit alternatives
      ⟨id, verdict V (Waiver (Holds waived) (Holds manager) (Holds automated) (Holds backup) (Holds
          directive) (Holds clear) (Holds alternatives))⟩ := by
  simp [waiver, Waiver, codeOf_verdict, flag_iff, bit_iff, imp_iff, and_assoc]

theorem reversion_spec (id inEffect lost reverted : UInt64) :
    reversion id inEffect lost reverted =
      let V := Bit inEffect ∧ Bit lost ∧ Bit reverted
      ⟨id, verdict V (Reversion (Holds inEffect) (Holds lost) (Holds reverted))⟩ := by
  simp [reversion, Reversion, codeOf_verdict, flag_iff, bit_iff, imp_iff, and_assoc]

theorem smgcs_spec (id covered participated planned briefed contained : UInt64) :
    smgcs id covered participated planned briefed contained =
      let V := Bit covered ∧ Bit participated ∧ Bit planned ∧ Bit briefed ∧ Bit contained
      ⟨id, verdict V (Participation (Holds covered) (Holds participated)),
        verdict V (Briefing (Holds planned) (Holds briefed)),
        verdict V (Contained (Holds planned) (Holds contained))⟩ := by
  simp [smgcs, Participation, Briefing, Contained, codeOf_verdict, flag_iff, bit_iff, imp_iff,
    and_assoc]

theorem pofz_spec (id applies airports standards within relocated : UInt64) :
    pofz id applies airports standards within relocated =
      let V := Bit applies ∧ Bit airports ∧ Bit standards ∧ Bit within ∧ Bit relocated
      ⟨id, verdict V (ZoneCoordination (Holds applies) (Holds airports) (Holds standards)),
        verdict V (HoldLines (Holds applies) (Holds within) (Holds relocated))⟩ := by
  simp [pofz, ZoneCoordination, HoldLines, codeOf_verdict, flag_iff, bit_iff, imp_iff, and_assoc]

theorem deicePlan_spec (id requested participates center annual triggers notices atcTrigger
    submitted : UInt64) :
    deicePlan id requested participates center annual triggers notices atcTrigger submitted =
      let V := Bit requested ∧ Bit participates ∧ Bit center ∧ Bit annual ∧ Bit triggers ∧
        Bit notices ∧ Bit atcTrigger ∧ Bit submitted
      ⟨id, verdict V (ManagerParticipation (Holds requested) (Holds participates)),
        verdict V (CenterParticipation (Holds requested) (Holds center)),
        verdict V (Review (Holds requested) (Holds annual)),
        verdict V (PlanContent (Holds requested) (Holds triggers) (Holds notices)),
        verdict V (Approval (Holds requested) (Holds atcTrigger) (Holds submitted))⟩ := by
  simp [deicePlan, ManagerParticipation, CenterParticipation, Review, PlanContent, Approval,
    codeOf_verdict, flag_iff, bit_iff, imp_iff, and_assoc]

theorem deiceContent_spec (id requested strategies feedback : UInt64) :
    deiceContent id requested strategies feedback =
      let V := Bit requested ∧ Bit strategies ∧ Bit feedback
      ⟨id, verdict V (Strategies (Holds requested) (Holds strategies)),
        verdict V (Feedback (Holds requested) (Holds feedback))⟩ := by
  simp [deiceContent, Strategies, Feedback, codeOf_verdict, flag_iff, bit_iff, imp_iff, and_assoc]

theorem deiceTraining_spec (id requested kind delivered operations icing queue : UInt64) :
    deiceTraining id requested kind delivered operations icing queue =
      let V := Bit requested ∧ Within kind 1 2 ∧ Bit delivered ∧ Bit operations ∧ Bit icing ∧
        Bit queue
      ⟨id, verdict V (Training (Holds requested) (Holds delivered) (Holds operations) (Holds icing)
          (Holds queue))⟩ := by
  simp [deiceTraining, Training, codeOf_verdict, flag_iff, bit_iff, tag_iff, imp_iff, and_assoc]

theorem deiceEvent_spec (id requested event coordinated forwarded imbalance adjusted : UInt64) :
    deiceEvent id requested event coordinated forwarded imbalance adjusted =
      let V := Bit requested ∧ Within event 1 3 ∧ Bit coordinated ∧ Bit forwarded ∧ Bit imbalance ∧
        Bit adjusted
      ⟨id, verdict V (EventCoordination (Holds requested) (Holds coordinated)),
        verdict V (EventForwarding (Holds requested) (Holds forwarded)),
        verdict V (Balance (Holds requested) (Holds imbalance) (Holds adjusted))⟩ := by
  simp [deiceEvent, EventCoordination, EventForwarding, Balance, codeOf_verdict, flag_iff, bit_iff,
    tag_iff, imp_iff, and_assoc]

theorem deiceRelease_spec (id requested edct compliant treated stopped released believes notified :
    UInt64) :
    deiceRelease id requested edct compliant treated stopped released believes notified =
      let V := Bit requested ∧ Bit edct ∧ Bit compliant ∧ Bit treated ∧ Bit stopped ∧ Bit released ∧
        Bit believes ∧ Bit notified
      ⟨id, verdict V (DepartureTime (Holds requested) (Holds edct) (Holds compliant)),
        verdict V (Release (Holds requested) (Holds treated) (Holds stopped) (Holds released)),
        verdict V (Notification (Holds requested) (Holds believes) (Holds notified))⟩ := by
  simp [deiceRelease, DepartureTime, Release, Notification, codeOf_verdict, flag_iff, flag_false,
    bit_iff, imp_iff, and_assoc]

theorem deiceCapacity_spec (id requested reduced allocated automatic : UInt64) :
    deiceCapacity id requested reduced allocated automatic =
      let V := Bit requested ∧ Bit reduced ∧ Bit allocated ∧ Bit automatic
      ⟨id, verdict V (Allocation (Holds requested) (Holds reduced) (Holds allocated)),
        verdict V (NoExemption (Holds automatic))⟩ := by
  simp [deiceCapacity, Allocation, NoExemption, codeOf_verdict, flag_iff, flag_false, bit_iff,
    imp_iff, and_assoc]

theorem deiceAdvice_spec (id covered developed requested gateInPlan gateHeld : UInt64) :
    deiceAdvice id covered developed requested gateInPlan gateHeld =
      let V := Bit covered ∧ Bit developed ∧ Bit requested ∧ Bit gateInPlan ∧ Bit gateHeld
      ⟨id, verdict V (PlanAdvice (Holds covered) (Holds developed)),
        verdict V (GateHold (Holds requested) (Holds gateInPlan) (Holds gateHeld))⟩ := by
  simp [deiceAdvice, PlanAdvice, GateHold, codeOf_verdict, flag_iff, bit_iff, imp_iff, and_assoc]

/-! Findings over several calls. -/

/-- The readiness of a change: the `report` call and the `authority` call, for the actor that the
report names, both return 1 exactly when every action and actor word is in range and the report is
ready. -/
theorem ready_iff (id id' airport runway number action airport' runway' number' action'
    actor : UInt64) :
    ((report id airport runway number action airport' runway' number' action').a = 1 ∧
      (authority id' actor).a = 1) ↔
    (Within action 1 2 ∧ Within action' 1 2 ∧ Within actor 0 5) ∧
      Ready ⟨airport.toNat, runway.toNat, number.toNat, action.toNat⟩
        ⟨airport'.toNat, runway'.toNat, number'.toNat, action'.toNat⟩ actor.toNat := by
  rw [report_spec, authority_spec]
  simp only [verdict_one, Ready]
  exact ⟨fun ⟨⟨v, m⟩, ⟨w, a⟩⟩ => ⟨⟨v.1, v.2, w⟩, m, a⟩,
    fun ⟨⟨v, v', w⟩, m, a⟩ => ⟨⟨⟨v, v'⟩, m⟩, ⟨w, a⟩⟩⟩

/-- The consideration of the known safety factors: for any list of factor calls, each with its
identity word, one per item or per other relevant factor, every call returns 1 exactly when every
item word is in range, every other word is Boolean, and every known factor was considered. -/
theorem factors_iff (l : List (UInt64 × UInt64 × UInt64 × UInt64)) :
    (∀ x ∈ l, (factor x.1 x.2.1 x.2.2.1 x.2.2.2).a = 1) ↔
      ∀ x ∈ l, (Within x.2.1 1 7 ∧ Bit x.2.2.1 ∧ Bit x.2.2.2) ∧
        Factor (Holds x.2.2.1) (Holds x.2.2.2) := by
  simp only [factor_spec, verdict_one]

end Demos.ATC.FacilityPlan
