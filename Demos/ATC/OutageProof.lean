module

public import Demos.ATC.Outage
public import Demos.ATC.OutageWords
public import Demos.ATC.RescueProof

@[expose] public section

/-! The outage words against the specification over arbitrary records and streams.

`specState` is the state that the specification gives a record that is not contradictory, read
from `facts`, `Passed`, `Early`, `Ever`, and `Operated`.  `step_spec` shows that the word step on
an event of the change moves `specState` of a record to `specState` of the record with the event,
and `run_spec` folds it: after any record the conflict bit is set exactly when the record is
contradictory, and otherwise the state is `specState`.  `findings_spec` gives each of the seven
finding words as the code of its finding for every record.

`outageWords k es` follows the host over a stream: from three zero words, the call of `outage` for
each event with its own key.  `outage_fold` shows that the words after any stream with positive
keys are those of the change's record, so `outage_findings` gives the findings of every prefix of
every stream, and `unrelated_event` shows that an event of another change leaves the words.
`capability_word` gives `capWord`, the fold of `permit` over the `available` words of any positive
keys that include every key of the stream, as the code of `Capability` of the stream.  `joint`
gives the word of `permit` on the coverage reply of `Rescue.Words.capability` for a proposed
operation and that capability word as the code of `Proposal` of `Rescue.Operation` and
`Capability`, and `joint_necessity` is its case met.  `duties_persist` states that no later event
of a record that stays consistent repairs a failed immediate duty or a failed operations finding,
and `restored_keeps` that a return to available capability changes no immediate duty and keeps a
failed or unknown operations finding. -/

namespace Demos.ATC.Outage

open Demos.ATC.Rescue (Outcome kinds Ordered lastTime truthWord kinds_snoc mem_kinds_snoc
  lastTime_snoc ordered_snoc_iff ordered_prefix takeWhile_snoc takeWhile_self someSplit_snoc)
open Demos.ATC.Outage.Words

/-! ## Words of an act -/

def Act.tag : Act → UInt64
  | .change .. => 1 | .carriers .. => 2 | .notam .. => 3 | .inspector _ => 4 | .due => 5
  | .operation => 6 | .restored => 7 | .clock => 8

def Act.x : Act → UInt64
  | .change u _ => truthWord u | .carriers a _ _ => truthWord a | .notam a _ => truthWord a
  | .inspector a => truthWord a | _ => 0

def Act.y : Act → UInt64
  | .change _ z => truthWord z | .carriers _ b _ => truthWord b | .notam _ c => truthWord c
  | _ => 0

def Act.z : Act → UInt64
  | .carriers _ _ c => truthWord c | _ => 0

theorem truth_le (b : Option Bool) : truthWord b ≤ 2 := by
  rcases b with _ | _ | _ <;> decide

theorem act_ok (a : Act) : actOk a.tag a.x a.y a.z = true := by
  cases a with
  | change u z => rcases u with _ | _ | _ <;> rcases z with _ | _ | _ <;> decide
  | carriers a b c =>
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;> decide
  | notam a c => rcases a with _ | _ | _ <;> rcases c with _ | _ | _ <;> decide
  | inspector a => rcases a with _ | _ | _ <;> decide
  | _ => decide

/-- What each act's words do in `advance`, against the classifiers of the specification. -/
theorem act_words (a : Act) :
    (a.tag == 5) = decide (a = .due) ∧
    (a.tag == 2 && a.x == 1 && a.y == 1 && a.z == 1) = carrierDone a ∧
    (a.tag == 2 && a.x != 2 && a.y != 2 && a.z != 2) = carrierMay a ∧
    (a.tag == 3 && a.x == 1) = contentDone a ∧ (a.tag == 3 && a.x != 2) = contentMay a ∧
    (a.tag == 3 && a.y == 1) = closureDone a ∧ (a.tag == 3 && a.y != 2) = closureMay a ∧
    (a.tag == 4 && a.x == 1) = inspectorDone a ∧ (a.tag == 4 && a.x != 2) = inspectorMay a ∧
    (a.tag == 7) = decide (a = .restored) ∧ (a.tag == 6) = decide (a = .operation) ∧
    (a.tag == 3 && a.y == 0) = closingUnknown a ∧ (a.tag == 1) = a.isChange := by
  cases a with
  | change u z => rcases u with _ | _ | _ <;> rcases z with _ | _ | _ <;> decide
  | carriers a b c =>
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;> decide
  | notam a c => rcases a with _ | _ | _ <;> rcases c with _ | _ | _ <;> decide
  | inspector a => rcases a with _ | _ | _ <;> decide
  | _ => decide

/-! ## The state that a record gives -/

/-- The state that the record gives each field. -/
def specState (rs : List (Act × UInt64)) : State :=
  ⟨lastTime rs, !rs.isEmpty, false, if rs.isEmpty then 0 else truthWord (facts rs).1,
    if rs.isEmpty then 0 else truthWord (facts rs).2, decide (Passed rs),
    decide (Early rs carrierDone), decide (Early rs carrierMay), decide (Early rs contentDone),
    decide (Early rs contentMay), decide (Early rs closureDone), decide (Early rs closureMay),
    decide (Early rs inspectorDone), decide (Early rs inspectorMay),
    decide (Act.restored ∈ kinds rs), decide (Operated rs), decide (Ever rs closureDone),
    decide (Ever rs closingUnknown)⟩

/-- The state after the events of a record, from the state words 0. -/
def run (rs : List (Act × UInt64)) : State :=
  rs.foldl (fun s x => step s x.1.tag x.1.x x.1.y x.1.z x.2) (unpack 0 0 0)

theorem run_snoc (rs : List (Act × UInt64)) (x : Act × UInt64) :
    run (rs ++ [x]) = step (run rs) x.1.tag x.1.x x.1.y x.1.z x.2 := by
  simp [run, List.foldl_append]

/-! ## One more event -/

theorem facts_snoc {rs : List (Act × UInt64)} (ne : rs ≠ []) (x : Act × UInt64) :
    facts (rs ++ [x]) = facts rs := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil ne
  rcases y with ⟨a, t⟩
  cases a <;> rfl

theorem beforeDue_self {rs : List (Act × UInt64)} (np : ¬Passed rs) : beforeDue rs = rs := by
  unfold beforeDue
  apply takeWhile_self
  intro y m
  simp only [bne_iff_ne, ne_eq]
  exact fun e => np (by simp only [Passed, kinds, List.mem_map]; exact ⟨y, m, e⟩)

theorem beforeDue_snoc (rs : List (Act × UInt64)) (x : Act × UInt64) :
    beforeDue (rs ++ [x]) =
      if Passed rs then beforeDue rs else if x.1 = .due then rs else rs ++ [x] := by
  by_cases p : Passed rs
  · have : ¬(rs.all fun y => y.1 != .due) = true := by
      intro hall
      obtain ⟨y, m, e⟩ := List.mem_map.mp p
      have := List.all_eq_true.mp hall y m
      simp [e] at this
    unfold beforeDue
    rw [takeWhile_snoc]
    simp [this, p]
  · have all : (rs.all fun y => y.1 != .due) = true := by
      simp only [List.all_eq_true, bne_iff_ne, ne_eq]
      intro y m e
      exact p (by simp only [Passed, kinds, List.mem_map]; exact ⟨y, m, e⟩)
    have self := beforeDue_self p
    unfold beforeDue at self ⊢
    rw [takeWhile_snoc]
    by_cases e : x.1 = .due
    · simp [all, p, e]
    · simp [all, p, e]

/-- No classifier of a duty holds for the boundary. -/
theorem early_snoc (rs : List (Act × UInt64)) (x : Act × UInt64) (p : Act → Bool)
    (hp : p .due = false) :
    Early (rs ++ [x]) p ↔ Early rs p ∨ (¬Passed rs ∧ p x.1 = true) := by
  unfold Early
  rw [beforeDue_snoc]
  by_cases pa : Passed rs
  · simp [pa]
  · rw [beforeDue_self pa]
    by_cases e : x.1 = .due
    · simp only [pa, e, ↓reduceIte, not_false_eq_true, true_and]
      constructor
      · exact .inl
      · rintro (h | h)
        · exact h
        · rw [hp] at h
          cases h
    · simp [pa, e]

theorem ever_snoc (rs : List (Act × UInt64)) (x : Act × UInt64) (p : Act → Bool) :
    Ever (rs ++ [x]) p ↔ Ever rs p ∨ p x.1 = true := by
  simp [Ever]

theorem operated_snoc (rs : List (Act × UInt64)) (x : Act × UInt64) :
    Operated (rs ++ [x]) ↔ Operated rs ∨ (x.1 = .operation ∧ Act.restored ∉ kinds rs) := by
  unfold Operated
  have := someSplit_snoc (l := rs) (x := x)
    (P := fun u y _ => y.1 = .operation ∧ Act.restored ∉ kinds u)
  simpa [Demos.ATC.Rescue.SomeSplit] using this

theorem early_word (rs : List (Act × UInt64)) (x : Act × UInt64) (p : Act → Bool)
    (hp : p .due = false) :
    (decide (Early rs p) || (!decide (Passed rs) && p x.1)) = decide (Early (rs ++ [x]) p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, early_snoc rs x p hp]
  simp

theorem ever_word (rs : List (Act × UInt64)) (x : Act × UInt64) (p : Act → Bool) :
    (decide (Ever rs p) || p x.1) = decide (Ever (rs ++ [x]) p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ever_snoc]
  simp

theorem mem_word (rs : List (Act × UInt64)) (x : Act × UInt64) (a : Act) :
    (decide (a ∈ kinds rs) || decide (x.1 = a)) = decide (a ∈ kinds (rs ++ [x])) := by
  by_cases h : a ∈ kinds rs
  · have : a ∈ kinds (rs ++ [x]) := mem_kinds_snoc.mpr (.inl h)
    simp [h, this]
  · by_cases e : x.1 = a
    · have : a ∈ kinds (rs ++ [x]) := mem_kinds_snoc.mpr (.inr e.symm)
      simp [h, e, this]
    · have : a ∉ kinds (rs ++ [x]) := fun m => (mem_kinds_snoc.mp m).elim h (fun e' => e e'.symm)
      simp [h, e, this]

theorem passed_word (rs : List (Act × UInt64)) (x : Act × UInt64) :
    (decide (Passed rs) || decide (x.1 = .due)) = decide (Passed (rs ++ [x])) := by
  unfold Passed
  exact mem_word rs x .due

theorem restored_word (rs : List (Act × UInt64)) (x : Act × UInt64) :
    (decide (Act.restored ∈ kinds rs) || decide (x.1 = .restored)) =
      decide (Act.restored ∈ kinds (rs ++ [x])) := by
  exact mem_word rs x .restored

theorem operated_word (rs : List (Act × UInt64)) (x : Act × UInt64) :
    (decide (Operated rs) || (decide (x.1 = .operation) && !decide (Act.restored ∈ kinds rs))) =
      decide (Operated (rs ++ [x])) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, operated_snoc]
  simp

/-- One event that is not a change, on the state of a started record, gives the state of the
longer record. -/
theorem advance_spec {rs : List (Act × UInt64)} (ne : rs ≠ []) (x : Act × UInt64) :
    advance (specState rs) x.1.tag x.1.x x.1.y x.1.z x.2 = specState (rs ++ [x]) := by
  obtain ⟨a, t⟩ := x
  obtain ⟨w5, wcd, wcm, wnd, wnm, wzd, wzm, wid, wim, w7, w6, wcu, -⟩ := act_words a
  have e : rs.isEmpty = false := List.isEmpty_eq_false_iff.mpr ne
  have e' : (rs ++ [(a, t)]).isEmpty = false := by simp
  simp only [advance, specState, e, e', facts_snoc ne, lastTime_snoc, w5, wcd, wcm, wnd, wnm, wzd,
    wzm, wid, wim, w7, w6, wcu]
  rw [passed_word rs (a, t), restored_word rs (a, t), operated_word rs (a, t),
    early_word rs (a, t) carrierDone rfl, early_word rs (a, t) carrierMay rfl,
    early_word rs (a, t) contentDone rfl, early_word rs (a, t) contentMay rfl,
    early_word rs (a, t) closureDone rfl, early_word rs (a, t) closureMay rfl,
    early_word rs (a, t) inspectorDone rfl, early_word rs (a, t) inspectorMay rfl,
    ever_word rs (a, t) closureDone, ever_word rs (a, t) closingUnknown]

theorem specState_nil : specState [] = unpack 0 0 0 := by decide

theorem begins_snoc {rs : List (Act × UInt64)} (ne : rs ≠ []) (x : Act × UInt64) :
    Begins (rs ++ [x]) ↔ Begins rs ∧ x.1.isChange = false := by
  obtain ⟨⟨a, t⟩, ys, rfl⟩ := List.exists_cons_of_ne_nil ne
  cases a <;> simp [Begins, List.mem_append, or_imp, forall_and]

theorem broken_snoc_iff {rs : List (Act × UInt64)} (nb : ¬Broken rs) (ne : rs ≠ [])
    (x : Act × UInt64) :
    Broken (rs ++ [x]) ↔ x.1.isChange = true ∨ x.2.toNat < (lastTime rs).toNat := by
  have f : Begins rs ∧ Ordered rs ∧ ¬Contradicts rs := by simpa [Broken, ne] using nb
  have c : Contradicts (rs ++ [x]) ↔ Contradicts rs := by simp only [Contradicts, facts_snoc ne]
  simp only [Broken, ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false, not_false_eq_true,
    true_and, begins_snoc ne, ordered_snoc_iff f.2.1, ne, false_or, c, f.1, f.2.2]
  constructor
  · intro h
    by_cases ch : x.1.isChange = true
    · exact .inl ch
    · refine .inr ?_
      apply Classical.byContradiction
      intro nlt
      exact h ⟨by simpa using ch, by omega, trivial⟩
  · rintro (ch | lt) ⟨nc, le⟩
    · rw [ch] at nc
      cases nc
    · have := le.1
      omega

/-- From the state of an unbroken record, one event gives a contradictory state exactly when the
longer record is broken, and otherwise the state of the longer record. -/
theorem step_spec {rs : List (Act × UInt64)} (nb : ¬Broken rs) (x : Act × UInt64) :
    (step (specState rs) x.1.tag x.1.x x.1.y x.1.z x.2).conflict = decide (Broken (rs ++ [x])) ∧
      (¬Broken (rs ++ [x]) →
        step (specState rs) x.1.tag x.1.x x.1.y x.1.z x.2 = specState (rs ++ [x])) := by
  obtain ⟨a, t⟩ := x
  have w1 := (act_words a).2.2.2.2.2.2.2.2.2.2.2.2
  by_cases e : rs = []
  · subst e
    rw [specState_nil]
    simp only [List.nil_append]
    by_cases ch : a.isChange = true
    · cases a with
      | change u z =>
        have hb : Broken [(Act.change u z, t)] ↔ z = some true ∧ u = some false := by
          simp [Broken, Begins, Contradicts, facts, Ordered]
        have no : ¬Operated [(Act.change u z, t)] := by
          rintro ⟨u', x', w', eq, op, -⟩
          obtain ⟨-, rfl, -⟩ := Demos.ATC.Rescue.single_split eq
          cases op
        refine ⟨?_, fun nb' => ?_⟩
        · rcases u with _ | _ | _ <;> rcases z with _ | _ | _ <;>
            simp [step, unpack, hb, Act.tag, Act.x, Act.y, truthWord]
        · simp [step, unpack, specState, Act.tag, Act.x, Act.y, lastTime, facts, Passed, Early,
            Ever, kinds, beforeDue, no, carrierDone, carrierMay, contentDone, contentMay,
            closureDone, closureMay, inspectorDone, inspectorMay, closingUnknown]
          rcases u with _ | _ | _ <;> rcases z with _ | _ | _ <;> simp_all [truthWord]
      | _ => cases ch
    · have b : Broken [(a, t)] := ⟨by simp, fun ⟨bg, _⟩ => by
        cases a <;> simp_all [Begins, Act.isChange]⟩
      have t1 : (a.tag == 1) = false := by rw [w1]; simpa using ch
      refine ⟨?_, fun nb' => absurd b nb'⟩
      simp [step, unpack, b, t1]
  · have bi := broken_snoc_iff nb e (a, t)
    have started : (specState rs).started = true := by simp [specState, e]
    have conflict : (specState rs).conflict = false := rfl
    simp only at bi
    by_cases ch : a.isChange = true
    · have b : Broken (rs ++ [(a, t)]) := bi.mpr (.inl ch)
      have t1 : (a.tag == 1) = true := by rw [w1, ch]
      exact ⟨by simp [step, conflict, started, t1, b], fun nb' => absurd b nb'⟩
    · have t1 : (a.tag == 1) = false := by rw [w1]; simpa using ch
      by_cases lt : t.toNat < (lastTime rs).toNat
      · have b : Broken (rs ++ [(a, t)]) := bi.mpr (.inr lt)
        have lt' : t < (specState rs).last := UInt64.lt_iff_toNat_lt.mpr lt
        exact ⟨by simp [step, conflict, started, t1, lt', b], fun nb' => absurd b nb'⟩
      · have nb' : ¬Broken (rs ++ [(a, t)]) := fun b => (bi.mp b).elim ch lt
        have lt' : ¬t < (specState rs).last := fun h => lt (UInt64.lt_iff_toNat_lt.mp h)
        have st : step (specState rs) a.tag a.x a.y a.z t =
            advance (specState rs) a.tag a.x a.y a.z t := by
          simp [step, conflict, started, t1, lt']
        rw [st, advance_spec e (a, t)]
        exact ⟨by simp [specState, nb'], fun _ => rfl⟩

theorem broken_mono {rs : List (Act × UInt64)} (b : Broken rs) (x : Act × UInt64) :
    Broken (rs ++ [x]) := by
  refine ⟨by simp, fun ⟨bg, o, nc⟩ => b.2 ⟨?_, ordered_prefix o, ?_⟩⟩
  · exact ((begins_snoc b.1 x).mp bg).1
  · simpa only [Contradicts, facts_snoc b.1] using nc

/-- After any record, the state is contradictory exactly when the record is broken, and otherwise
it is the state that the record gives. -/
theorem run_spec (rs : List (Act × UInt64)) :
    (run rs).conflict = decide (Broken rs) ∧ (¬Broken rs → run rs = specState rs) := by
  induction rs using Demos.ATC.Issued.concat_induction with
  | nil => exact ⟨by decide, fun _ => specState_nil.symm⟩
  | concat rs x ih =>
    by_cases b : Broken rs
    · have b' := broken_mono b x
      have c : (run rs).conflict = true := by simpa [b] using ih.1
      exact ⟨by simp [run_snoc, step, c, b'], fun nb => absurd b' nb⟩
    · rw [run_snoc, ih.2 b]
      exact step_spec b x

/-! ## The findings -/

open Demos.ATC.Rescue (Outcome.code Outcome.code_inj) in
theorem duty_spec (a : Option Bool) (done may passed : Prop) [Decidable done] [Decidable may]
    [Decidable passed] (o : Outcome) :
    duty (truthWord a) (decide done) (decide may) (decide passed) = o.code ↔
      Duty a done may passed o := by
  rcases a with _ | _ | _ <;> by_cases d : done <;> by_cases m : may <;> by_cases p : passed <;>
    cases o <;> simp [duty, Duty, truthWord, d, m, p, Outcome.code]

theorem notify_word (u z : Option Bool) :
    notifyWord (truthWord u) (truthWord z) = truthWord (notify (u, z)) := by
  rcases u with _ | _ | _ <;> rcases z with _ | _ | _ <;> decide

theorem finding_iff {rs : List (Act × UInt64)} (nb : ¬Broken rs) {F : Outcome → Prop}
    (hF : ¬F .inconsistent) (o : Outcome) : Finding rs F o ↔ F o := by
  cases o <;> simp [Finding, nb, hF]

theorem finding_broken {rs : List (Act × UInt64)} (b : Broken rs) (F : Outcome → Prop)
    (o : Outcome) : Finding rs F o ↔ o = .inconsistent := by
  cases o <;> simp [Finding, b]

open Demos.ATC.Rescue (Outcome.code) in
theorem operations_word (z : Option Bool) (operated restored : Prop) [Decidable operated]
    [Decidable restored] (o : Outcome) :
    (if truthWord z == 2 then (1 : UInt64) else if decide operated then
        (if truthWord z == 1 then 2 else 4) else if decide restored then 1 else 3) = o.code ↔
      match o with
      | .failed => z = some true ∧ operated
      | .unknown => z = none ∧ operated
      | .met => z = some false ∨ (¬operated ∧ restored)
      | .pending => z ≠ some false ∧ ¬operated ∧ ¬restored
      | .inconsistent => False := by
  rcases z with _ | _ | _ <;> by_cases op : operated <;> by_cases r : restored <;> cases o <;>
    simp [truthWord, op, r, Outcome.code]

open Demos.ATC.Rescue (Outcome.code) in
theorem available_word (z : Option Bool) (restored : Prop) [Decidable restored] (o : Outcome) :
    (if (truthWord z == 2 || decide restored) then (1 : UInt64) else if truthWord z == 1 then 2
        else 4) = o.code ↔
      match o with
      | .met => z = some false ∨ restored
      | .failed => z = some true ∧ ¬restored
      | .unknown => z = none ∧ ¬restored
      | _ => False := by
  rcases z with _ | _ | _ <;> by_cases r : restored <;> cases o <;>
    simp [truthWord, r, Outcome.code]

open Demos.ATC.Rescue (Outcome.code) in
theorem closed_word (c m : Prop) [Decidable c] [Decidable m] (o : Outcome) :
    (if decide c then (1 : UInt64) else if decide m then 4 else 3) = o.code ↔
      match o with
      | .met => c
      | .unknown => ¬c ∧ m
      | .pending => ¬c ∧ ¬m
      | _ => False := by
  by_cases hc : c <;> by_cases hm : m <;> cases o <;> simp [hc, hm, Outcome.code]

open Demos.ATC.Rescue (Outcome.code) in
/-- The findings after any record are the codes of the specification's findings. -/
theorem findings_spec (rs : List (Act × UInt64)) (o : Outcome) :
    ((findings (run rs)).1 = o.code ↔ Carriers rs o) ∧
      ((findings (run rs)).2.1 = o.code ↔ Content rs o) ∧
      ((findings (run rs)).2.2.1 = o.code ↔ Closure rs o) ∧
      ((findings (run rs)).2.2.2.1 = o.code ↔ Inspector rs o) ∧
      ((findings (run rs)).2.2.2.2.1 = o.code ↔ Operations rs o) ∧
      ((findings (run rs)).2.2.2.2.2.1 = o.code ↔ Available rs o) ∧
      ((findings (run rs)).2.2.2.2.2.2 = o.code ↔ Closed rs o) := by
  have r := run_spec rs
  by_cases b : Broken rs
  · have c : (run rs).conflict = true := by simpa [b] using r.1
    simp only [findings, c, ↓reduceIte, Carriers, Content, Closure, Inspector, Operations,
      Available, Closed, finding_broken b]
    cases o <;> simp [Outcome.code]
  · rw [r.2 b]
    by_cases e : rs = []
    · subst e
      cases o <;> simp [findings, specState, Carriers, Content, Closure, Inspector, Operations,
        Available, Closed, Finding, Duty, OperationsF, AvailableF, ClosedF, facts, notify, Ever,
        Outcome.code, b]
    · have ne : rs.isEmpty = false := List.isEmpty_eq_false_iff.mpr e
      simp only [findings, specState, ne, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, notify_word, Prod.eta]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [duty_spec, Carriers, finding_iff b (by simp [Duty])]
      · rw [duty_spec, Content, finding_iff b (by simp [Duty])]
      · rw [duty_spec, Closure, finding_iff b (by simp [Duty])]
      · rw [← Bool.decide_and, ← Bool.decide_and, duty_spec, Inspector,
          finding_iff b (by simp [Duty])]
      · rw [operations_word, Operations, finding_iff b (by simp [OperationsF])]
        cases o <;> rfl
      · rw [available_word, Available, finding_iff b (by simp [AvailableF])]
        cases o <;> rfl
      · rw [closed_word, Closed, finding_iff b (by simp [ClosedF])]
        cases o <;> rfl

/-! ## The words of a stream -/

/-- The fact fields in range. -/
def Fits (s : State) : Prop := s.unable ≤ 2 ∧ s.zero ≤ 2

theorem facts_round : ∀ a b c d e : Bool, ∀ u z : Fin 3,
    let f := bit a 1 + bit b 2 + u.val.toUInt64 * 4 + z.val.toUInt64 * 16 + bit c 64 +
      bit d 128 + bit e 256
    (f &&& 1 != 0) = a ∧ (f &&& 2 != 0) = b ∧ (f >>> 2) &&& 3 = u.val.toUInt64 ∧
      (f >>> 4) &&& 3 = z.val.toUInt64 ∧ (f &&& 64 != 0) = c ∧ (f &&& 128 != 0) = d ∧
      (f &&& 256 != 0) = e ∧ f < 512 := by
  decide +kernel

theorem duties_round : ∀ a b c d e f g h i j : Bool,
    let w := bit a 1 + bit b 2 + bit c 4 + bit d 8 + bit e 16 + bit f 32 + bit g 64 + bit h 128 +
      bit i 256 + bit j 512
    (w &&& 1 != 0) = a ∧ (w &&& 2 != 0) = b ∧ (w &&& 4 != 0) = c ∧ (w &&& 8 != 0) = d ∧
      (w &&& 16 != 0) = e ∧ (w &&& 32 != 0) = f ∧ (w &&& 64 != 0) = g ∧ (w &&& 128 != 0) = h ∧
      (w &&& 256 != 0) = i ∧ (w &&& 512 != 0) = j ∧ w < 1024 := by
  decide +kernel

theorem fin3_of_le {x : UInt64} (h : x ≤ 2) : ∃ u : Fin 3, x = u.val.toUInt64 := by
  have := UInt64.le_iff_toNat_le.mp h
  simp at this
  exact ⟨⟨x.toNat, by omega⟩, by simp⟩

theorem unpack_pack {s : State} (h : Fits s) :
    unpack s.last (packFacts s) (packDuties s) = s ∧
      stateOk (packFacts s) (packDuties s) = true := by
  obtain ⟨la, st, cf, un, ze, pa, cd, cm, nd, nm, zd, zm, id, im, re, op, cl, cu⟩ := s
  obtain ⟨hu, hz⟩ := h
  obtain ⟨u, rfl⟩ := fin3_of_le hu
  obtain ⟨z, rfl⟩ := fin3_of_le hz
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := facts_round st cf pa re op u z
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ :=
    duties_round cd cm nd nm zd zm id im cl cu
  simp only [unpack, packFacts, packDuties, stateOk] at *
  simp only [f1, f2, f3, f4, f5, f6, f7, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, f8, d11,
    hu, hz, decide_true, Bool.and_true]
  constructor <;> simp_all

theorem fits_step {s : State} (h : Fits s) (tag : UInt64) {x y : UInt64} (hx : x ≤ 2) (hy : y ≤ 2)
    (z t : UInt64) : Fits (step s tag x y z t) := by
  unfold step advance
  split
  · exact h
  split
  · split
    · exact h
    · exact ⟨hx, hy⟩
  split
  · exact h
  · exact h

theorem act_x_le (a : Act) : a.x ≤ 2 := by
  cases a <;> simp [Act.x, truth_le]

theorem act_y_le (a : Act) : a.y ≤ 2 := by
  cases a <;> simp [Act.y, truth_le]

theorem fits_run (rs : List (Act × UInt64)) : Fits (run rs) := by
  induction rs using Demos.ATC.Issued.concat_induction with
  | nil => exact ⟨by decide, by decide⟩
  | concat rs x ih =>
    rw [run_snoc]
    exact fits_step ih _ (act_x_le _) (act_y_le _) _ _

abbrev Ten := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64

/-- The ten result words of the state `n`: its state words and its findings. -/
def results (n : State) : Ten :=
  (n.last, packFacts n, packDuties n, (findings n).1, (findings n).2.1, (findings n).2.2.1,
    (findings n).2.2.2.1, (findings n).2.2.2.2.1, (findings n).2.2.2.2.2.1,
    (findings n).2.2.2.2.2.2)

/-- The words of the change `k` after each event of a stream, from the state words 0, with the
findings of the empty record. -/
def outageWords (k : UInt64) (es : List Event) : Ten :=
  es.foldl (fun w e => outage k w.1 w.2.1 w.2.2.1 e.key e.act.tag e.act.x e.act.y e.act.z e.time)
    (results (unpack 0 0 0))

theorem outage_event {k : UInt64} (hk : k ≠ 0) {s : State} (h : Fits s) (e : Event)
    (he : e.key ≠ 0) :
    outage k s.last (packFacts s) (packDuties s) e.key e.act.tag e.act.x e.act.y e.act.z e.time =
      results (if e.key = k then step s e.act.tag e.act.x e.act.y e.act.z e.time else s) := by
  obtain ⟨u, ok⟩ := unpack_pack h
  have hk' : (k == 0) = false := by simpa using hk
  have he' : (e.key == 0) = false := by simpa using he
  unfold outage
  simp only [hk', he', ok, act_ok, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    u]
  by_cases ek : e.key = k
  · simp [ek, results]
  · simp [ek, results]

theorem recordOf_snoc (k : UInt64) (es : List Event) (e : Event) :
    recordOf k (es ++ [e]) = recordOf k es ++ if e.key = k then [(e.act, e.time)] else [] := by
  by_cases ek : e.key = k <;> simp [recordOf, ek]

/-- The words of the change `k` after any stream whose keys are positive are the results of the
state of its record: the events of other changes leave them. -/
theorem outage_fold {k : UInt64} (hk : k ≠ 0) (es : List Event) (keys : ∀ e ∈ es, e.key ≠ 0) :
    outageWords k es = results (run (recordOf k es)) := by
  induction es using Demos.ATC.Issued.concat_induction with
  | nil => rfl
  | concat es e ih =>
    have ih' := ih (fun x m => keys x (by simp [m]))
    have step_words : outageWords k (es ++ [e]) =
        outage k (outageWords k es).1 (outageWords k es).2.1 (outageWords k es).2.2.1 e.key
          e.act.tag e.act.x e.act.y e.act.z e.time := by
      simp [outageWords, List.foldl_append]
    rw [step_words, ih', recordOf_snoc]
    have := outage_event hk (fits_run (recordOf k es)) e (keys e (by simp))
    simp only [results] at this ⊢
    rw [this]
    by_cases ek : e.key = k
    · simp [ek, run_snoc]
    · simp [ek]

open Demos.ATC.Rescue (Outcome.code) in
/-- After any stream with positive keys, the words of the change `k` give the codes of the
findings of its record, so on every prefix of the stream. -/
theorem outage_findings {k : UInt64} (hk : k ≠ 0) (es : List Event) (keys : ∀ e ∈ es, e.key ≠ 0)
    (o : Outcome) :
    ((outageWords k es).2.2.2.1 = o.code ↔ Carriers (recordOf k es) o) ∧
      ((outageWords k es).2.2.2.2.1 = o.code ↔ Content (recordOf k es) o) ∧
      ((outageWords k es).2.2.2.2.2.1 = o.code ↔ Closure (recordOf k es) o) ∧
      ((outageWords k es).2.2.2.2.2.2.1 = o.code ↔ Inspector (recordOf k es) o) ∧
      ((outageWords k es).2.2.2.2.2.2.2.1 = o.code ↔ Operations (recordOf k es) o) ∧
      ((outageWords k es).2.2.2.2.2.2.2.2.1 = o.code ↔ Available (recordOf k es) o) ∧
      ((outageWords k es).2.2.2.2.2.2.2.2.2 = o.code ↔ Closed (recordOf k es) o) := by
  rw [outage_fold hk es keys]
  exact findings_spec (recordOf k es) o

/-! ## A proposed operation -/

open Demos.ATC.Rescue (Outcome.code) in
theorem permit_codes (c a o : Outcome) :
    permit c.code a.code = o.code ↔ Proposal (· = c) (· = a) o := by
  cases c <;> cases a <;> cases o <;> decide

theorem proposal_congr {P Q : Outcome → Prop} {c a : Outcome} (hP : ∀ o, P o ↔ o = c)
    (hQ : ∀ o, Q o ↔ o = a) (o : Outcome) : Proposal P Q o ↔ Proposal (· = c) (· = a) o := by
  cases o <;> simp only [Proposal, hP, hQ]

open Demos.ATC.Rescue (Outcome.code Outcome.code_inj) in
/-- The value of a word that is the code of exactly one outcome of `P`. -/
theorem unique_of_code {w : UInt64} {P : Outcome → Prop} (hw : ∀ o, w = o.code ↔ P o) {c : Outcome}
    (hc : P c) : ∀ o, P o ↔ o = c := by
  have e : w = c.code := (hw c).mpr hc
  intro o
  rw [← hw, e, eq_comm, Outcome.code_inj]

theorem available_code (s : State) : ∃ a : Outcome, (findings s).2.2.2.2.2.1 = a.code := by
  unfold findings
  split
  · exact ⟨.inconsistent, rfl⟩
  split
  · exact ⟨.met, rfl⟩
  · dsimp only
    split
    · exact ⟨.met, rfl⟩
    split
    · exact ⟨.failed, rfl⟩
    · exact ⟨.unknown, rfl⟩

/-! ## The capability of every change -/

def decode (w : UInt64) : Outcome :=
  if w = 1 then .met else if w = 2 then .failed else if w = 3 then .pending
  else if w = 4 then .unknown else .inconsistent

open Demos.ATC.Rescue (Outcome.code) in
theorem decode_code (o : Outcome) : decode o.code = o := by
  cases o <;> decide

/-- The capability now of the change `k` after the stream, read from its word. -/
def availOf (k : UInt64) (es : List Event) : Outcome :=
  decode (outageWords k es).2.2.2.2.2.2.2.2.1

open Demos.ATC.Rescue (Outcome.code Outcome.code_inj) in
theorem avail_word {k : UInt64} (hk : k ≠ 0) (es : List Event) (keys : ∀ e ∈ es, e.key ≠ 0) :
    (outageWords k es).2.2.2.2.2.2.2.2.1 = (availOf k es).code ∧
      ∀ o, Available (recordOf k es) o ↔ o = availOf k es := by
  obtain ⟨a, ha⟩ := available_code (run (recordOf k es))
  have hw : (outageWords k es).2.2.2.2.2.2.2.2.1 = a.code := by
    rw [outage_fold hk es keys]
    exact ha
  have e : availOf k es = a := by simp only [availOf, hw, decode_code]
  refine ⟨by rw [hw, e], fun o => ?_⟩
  rw [← (outage_findings hk es keys o).2.2.2.2.2.1, hw, Outcome.code_inj, e]
  exact ⟨Eq.symm, Eq.symm⟩

theorem avail_ne_pending {k : UInt64} (hk : k ≠ 0) (es : List Event)
    (keys : ∀ e ∈ es, e.key ≠ 0) : availOf k es ≠ .pending := by
  intro h
  have a := ((avail_word hk es keys).2 (availOf k es)).mpr rfl
  rw [h] at a
  simp [Available, Finding, AvailableF] at a

/-- A key without events has no change, and its capability is available. -/
theorem avail_absent {k : UInt64} (hk : k ≠ 0) {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0)
    (absent : ∀ e ∈ es, e.key ≠ k) : availOf k es = .met := by
  have r : recordOf k es = [] := by
    simp only [recordOf, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
    exact absent
  simp only [availOf, outage_fold hk es keys, r]
  decide

/-- The join of two outcomes that `permit` computes on their codes. -/
def worst (a b : Outcome) : Outcome :=
  if a = .failed ∨ b = .failed then .failed
  else if a = .inconsistent ∨ b = .inconsistent then .inconsistent
  else if a = .met ∧ b = .met then .met else .unknown

open Demos.ATC.Rescue (Outcome.code) in
theorem permit_worst (a b : Outcome) : permit a.code b.code = (worst a b).code := by
  cases a <;> cases b <;> decide

/-- The join of a list of outcomes: failed when one is failed, inconsistent when none is failed
and one is inconsistent, met when all are met, and unknown otherwise. -/
def summary (as : List Outcome) : Outcome :=
  if as.any (decide <| · = .failed) then .failed
  else if as.any (decide <| · = .inconsistent) then .inconsistent
  else if as.all (decide <| · = .met) then .met else .unknown

theorem foldl_worst (as : List Outcome) {s : Outcome} (hs : s ≠ .pending) :
    as.foldl worst s = summary (s :: as) := by
  induction as generalizing s with
  | nil => cases s <;> first | rfl | exact absurd rfl hs
  | cons a as ih =>
    rw [List.foldl_cons, ih (by unfold worst; split <;> (try split) <;> (try split) <;> decide)]
    cases f : as.any (decide <| · = .failed) <;> cases i : as.any (decide <| · = .inconsistent) <;>
      cases m : as.all (decide <| · = .met) <;> cases s <;> cases a <;>
      simp [summary, worst, f, i, m] at hs ⊢

theorem summary_iff (as : List Outcome) :
    (summary as = .failed ↔ ∃ a ∈ as, a = .failed) ∧
      (summary as = .inconsistent ↔ (∀ a ∈ as, a ≠ .failed) ∧ ∃ a ∈ as, a = .inconsistent) ∧
      (summary as = .met ↔ (∀ a ∈ as, a ≠ .failed ∧ a ≠ .inconsistent) ∧ ∀ a ∈ as, a = .met) ∧
      (summary as = .unknown ↔ (∀ a ∈ as, a ≠ .failed ∧ a ≠ .inconsistent) ∧
        ¬∀ a ∈ as, a = .met) ∧
      summary as ≠ .pending := by
  unfold summary
  by_cases f : as.any (decide <| · = .failed) <;> by_cases i : as.any (decide <| · = .inconsistent) <;>
    by_cases m : as.all (decide <| · = .met) <;>
    simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq, not_exists, not_and] at f i m <;>
    simp [f, i, m] <;> grind

open Demos.ATC.Rescue (Outcome.code) in
theorem capWord_fold (es : List Event) (keys : ∀ e ∈ es, e.key ≠ 0) :
    ∀ (ks : List UInt64) (s : Outcome), (∀ k ∈ ks, k ≠ 0) →
      ks.foldl (fun w k => permit w (outageWords k es).2.2.2.2.2.2.2.2.1) s.code =
        ((ks.map (availOf · es)).foldl worst s).code
  | [], _, _ => rfl
  | k :: ks, s, hk => by
    simp only [List.foldl_cons, List.map_cons]
    rw [(avail_word (hk k (by simp)) es keys).1, permit_worst]
    exact capWord_fold es keys ks _ fun x m => hk x (by simp [m])

/-- The capability word over the keys `ks`: `permit` folded over the capability now of each
change, from 1. -/
def capWord (ks : List UInt64) (es : List Event) : UInt64 :=
  ks.foldl (fun w k => permit w (outageWords k es).2.2.2.2.2.2.2.2.1) 1

open Demos.ATC.Rescue (Outcome.code) in
theorem capWord_summary {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64}
    (hks : ∀ k ∈ ks, k ≠ 0) :
    capWord ks es = (summary (.met :: ks.map (availOf · es))).code := by
  rw [← foldl_worst _ (by decide), ← capWord_fold es keys ks .met hks]
  rfl

theorem values_iff {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64}
    (hks : ∀ k ∈ ks, k ≠ 0) (cover : ∀ e ∈ es, e.key ∈ ks) (q : Outcome → Prop) :
    ((∀ a ∈ Outcome.met :: ks.map (availOf · es), q a) ↔
        q .met ∧ ∀ e ∈ es, q (availOf e.key es)) ∧
      ((∃ a ∈ Outcome.met :: ks.map (availOf · es), q a) ↔
        q .met ∨ ∃ e ∈ es, q (availOf e.key es)) := by
  have split : ∀ k ∈ ks, availOf k es = .met ∨ ∃ e ∈ es, availOf e.key es = availOf k es :=
    fun k m => by
      by_cases h : ∃ e ∈ es, e.key = k
      · obtain ⟨e, he, rfl⟩ := h
        exact .inr ⟨e, he, rfl⟩
      · exact .inl (avail_absent (hks k m) keys fun e he ek => h ⟨e, he, ek⟩)
  have inl : ∀ e ∈ es, availOf e.key es ∈ Outcome.met :: ks.map (availOf · es) :=
    fun e he => List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (availOf · es)) (cover e he))
  constructor
  · constructor
    · intro h
      exact ⟨h _ (List.mem_cons.mpr (.inl rfl)), fun e he => h _ (inl e he)⟩
    · rintro ⟨qm, h⟩ a m
      rcases List.mem_cons.mp m with rfl | m
      · exact qm
      · obtain ⟨k, km, rfl⟩ := List.mem_map.mp m
        show q (availOf k es)
        rcases split k km with s | ⟨e, he, s⟩
        · rw [s]
          exact qm
        · rw [← s]
          exact h e he
  · constructor
    · rintro ⟨a, m, qa⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl qa
      · obtain ⟨k, km, rfl⟩ := List.mem_map.mp m
        have qa : q (availOf k es) := qa
        rcases split k km with s | ⟨e, he, s⟩
        · rw [s] at qa
          exact .inl qa
        · rw [← s] at qa
          exact .inr ⟨e, he, qa⟩
    · rintro (qm | ⟨e, he, h⟩)
      · exact ⟨_, List.mem_cons.mpr (.inl rfl), qm⟩
      · exact ⟨_, inl e he, h⟩

/-! ## The joint decision -/

open Demos.ATC.Rescue (Outcome.code Outcome.code_inj) in
/-- The capability word over any positive keys `ks` that include the key of every event of the
stream is the code of `Capability` of the stream: keys without events have no change. -/
theorem capability_word {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64}
    (hks : ∀ k ∈ ks, k ≠ 0) (cover : ∀ e ∈ es, e.key ∈ ks) (o : Outcome) :
    capWord ks es = o.code ↔ Capability es o := by
  rw [capWord_summary keys hks, Outcome.code_inj]
  have hA : ∀ e ∈ es, ∀ o, Available (recordOf e.key es) o ↔ o = availOf e.key es :=
    fun e he => (avail_word (keys e he) es keys).2
  have np : ∀ e ∈ es, availOf e.key es ≠ .pending :=
    fun e he => avail_ne_pending (keys e he) es keys
  have V := values_iff keys hks cover
  obtain ⟨sf, si, sm, su, sp⟩ := summary_iff (.met :: ks.map (availOf · es))
  cases o
  · rw [sm, (V _).1, (V _).1]
    simp only [Capability]
    constructor
    · rintro ⟨-, -, h⟩ e he
      exact (hA e he _).mpr (h e he).symm
    · intro h
      have h' : ∀ e ∈ es, availOf e.key es = .met := fun e he => ((hA e he _).mp (h e he)).symm
      refine ⟨⟨by decide, fun e he => ?_⟩, trivial, h'⟩
      rw [h' e he]
      decide
  · rw [sf, (V _).2]
    simp only [Capability]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · cases h
      · exact ⟨e, he, (hA e he _).mpr h.symm⟩
    · rintro ⟨e, he, h⟩
      exact .inr ⟨e, he, ((hA e he _).mp h).symm⟩
  · exact iff_of_false sp id
  · rw [su, (V _).1, (V _).1]
    simp only [Capability]
    constructor
    · rintro ⟨⟨-, h⟩, nm⟩
      refine ⟨fun e he => ⟨fun f => (h e he).1 ((hA e he _).mp f).symm,
        fun f => (h e he).2 ((hA e he _).mp f).symm⟩, ?_⟩
      have nall : ¬∀ e ∈ es, availOf e.key es = .met := fun a => nm ⟨trivial, a⟩
      obtain ⟨e, he, ne⟩ : ∃ e ∈ es, availOf e.key es ≠ .met := by
        refine Decidable.byContradiction fun c => nall fun e he => ?_
        exact Decidable.byContradiction fun n => c ⟨e, he, n⟩
      refine ⟨e, he, (hA e he _).mpr ?_⟩
      have h1 := h e he
      have h2 := np e he
      revert ne h1 h2
      cases availOf e.key es <;> simp
    · rintro ⟨h, e, he, u⟩
      refine ⟨⟨by decide, fun e he => ⟨fun f => (h e he).1 ((hA e he _).mpr f.symm),
        fun f => (h e he).2 ((hA e he _).mpr f.symm)⟩⟩, fun ⟨_, a⟩ => ?_⟩
      have u' := (hA e he _).mp u
      rw [a e he] at u'
      cases u'
  · rw [si, (V _).1, (V _).2]
    simp only [Capability]
    constructor
    · rintro ⟨⟨-, h⟩, i | ⟨e, he, i⟩⟩
      · cases i
      · exact ⟨fun e he f => h e he ((hA e he _).mp f).symm, e, he, (hA e he _).mpr i.symm⟩
    · rintro ⟨h, e, he, i⟩
      exact ⟨⟨by decide, fun e he f => h e he ((hA e he _).mpr f.symm)⟩,
        .inr ⟨e, he, ((hA e he _).mp i).symm⟩⟩

open Demos.ATC.Rescue (Outcome.code) in
theorem capWord_code {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64}
    (hks : ∀ k ∈ ks, k ≠ 0) : ∃ a : Outcome, capWord ks es = a.code :=
  ⟨_, capWord_summary keys hks⟩

open Demos.ATC.Rescue (Outcome.code Operation ready capability_reply conditionsRun Change
  Change.Valid Change.words) in
open Demos.ATC.Rescue.Words (capability) in
/-- A proposed air carrier operation after any operational record and any outage stream: the
permit word, from the coverage reply of `Rescue.capability` for the operation and the capability
word over keys that include every change of the stream, is the code of `Proposal` of
`Rescue.Operation` with the conditions in force and of `Capability` of the stream.  It is 1 only
when both are met: neither the loss record of (g)(3) nor any other input enters, so the 48 hours
of (g)(3) waive neither. -/
theorem joint (rs : List Change) (r l p : Option Nat) (valid : (Change.operation r l p).Valid)
    {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64} (hks : ∀ k ∈ ks, k ≠ 0)
    (cover : ∀ e ∈ es, e.key ∈ ks) (o : Outcome) :
    permit
        (capability (conditionsRun rs) (Change.operation r l p).words.1
          (Change.operation r l p).words.2.1 (Change.operation r l p).words.2.2.1
          (Change.operation r l p).words.2.2.2).2
        (capWord ks es) = o.code ↔
      Proposal (Operation r l p (ready rs)) (Capability es) o := by
  have hP := capability_reply rs (.operation r l p) valid
  have hQ := fun o => capability_word keys hks cover o
  obtain ⟨c, hc⟩ : ∃ c, Operation r l p (ready rs) c := ⟨_, Demos.ATC.Rescue.over_judge _ _⟩
  obtain ⟨a, ha⟩ := capWord_code keys hks (es := es) (ks := ks)
  have hc' := (hP c).mpr hc
  rw [proposal_congr (unique_of_code hP hc) (unique_of_code hQ ((hQ a).mp ha)), hc', ha]
  exact permit_codes c a o

open Demos.ATC.Rescue (Operation ready conditionsRun Change Change.Valid Change.words) in
open Demos.ATC.Rescue.Words (capability) in
/-- The joint necessity: a proposed air carrier operation is permitted only when the coverage of
(a) through (d) is met and the capability of every change of the stream is available, and then
it is. -/
theorem joint_necessity (rs : List Change) (r l p : Option Nat)
    (valid : (Change.operation r l p).Valid) {es : List Event} (keys : ∀ e ∈ es, e.key ≠ 0)
    {ks : List UInt64} (hks : ∀ k ∈ ks, k ≠ 0) (cover : ∀ e ∈ es, e.key ∈ ks) :
    permit
        (capability (conditionsRun rs) (Change.operation r l p).words.1
          (Change.operation r l p).words.2.1 (Change.operation r l p).words.2.2.1
          (Change.operation r l p).words.2.2.2).2
        (capWord ks es) = 1 ↔
      Operation r l p (ready rs) .met ∧ ∀ e ∈ es, Available (recordOf e.key es) .met :=
  joint rs r l p valid keys hks cover .met

/-! ## Persistence -/

theorem facts_append {rs : List (Act × UInt64)} (ne : rs ≠ []) (ext : List (Act × UInt64)) :
    facts (rs ++ ext) = facts rs := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil ne
  rcases y with ⟨a, t⟩
  cases a <;> rfl

theorem passed_append {rs : List (Act × UInt64)} (p : Passed rs) (ext : List (Act × UInt64)) :
    Passed (rs ++ ext) := by
  simp only [Passed, kinds, List.map_append, List.mem_append] at p ⊢
  exact .inl p

theorem beforeDue_append {rs : List (Act × UInt64)} (p : Passed rs) (ext : List (Act × UInt64)) :
    beforeDue (rs ++ ext) = beforeDue rs := by
  induction ext using Demos.ATC.Issued.concat_induction with
  | nil => simp
  | concat ext x ih =>
    rw [← List.append_assoc, beforeDue_snoc, ite_eq_left (passed_append p ext), ih]

theorem early_append {rs : List (Act × UInt64)} (p : Passed rs) (ext : List (Act × UInt64))
    (q : Act → Bool) : Early (rs ++ ext) q ↔ Early rs q := by
  simp only [Early, beforeDue_append p ext]

theorem operated_append {rs : List (Act × UInt64)} (h : Operated rs) (ext : List (Act × UInt64)) :
    Operated (rs ++ ext) := by
  obtain ⟨u, x, w, rfl, op, nr⟩ := h
  exact ⟨u, x, w ++ ext, by simp, op, nr⟩

/-- A failed immediate duty stays failed in every longer record that is not contradictory: no
later notice, corrected NOTAM, or return to available capability repairs it. -/
theorem duties_persist {rs : List (Act × UInt64)} (ext : List (Act × UInt64))
    (nb : ¬Broken (rs ++ ext)) :
    (Carriers rs .failed → Carriers (rs ++ ext) .failed) ∧
      (Content rs .failed → Content (rs ++ ext) .failed) ∧
      (Closure rs .failed → Closure (rs ++ ext) .failed) ∧
      (Inspector rs .failed → Inspector (rs ++ ext) .failed) ∧
      (Operations rs .failed → Operations (rs ++ ext) .failed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  all_goals
    have ne : rs ≠ [] := by
      rintro rfl
      simp [Carriers, Content, Closure, Inspector, Operations, Finding, Duty, OperationsF, facts,
        notify] at h
  · obtain ⟨-, nd, ap, p, nm⟩ := h
    refine ⟨nb, ?_⟩
    simp only [facts_append ne]
    exact ⟨fun d => nd ((early_append p ext _).mp d), ap, passed_append p ext,
      fun m => nm ((early_append p ext _).mp m)⟩
  · obtain ⟨-, nd, ap, p, nm⟩ := h
    refine ⟨nb, ?_⟩
    simp only [facts_append ne]
    exact ⟨fun d => nd ((early_append p ext _).mp d), ap, passed_append p ext,
      fun m => nm ((early_append p ext _).mp m)⟩
  · obtain ⟨-, nd, ap, p, nm⟩ := h
    refine ⟨nb, ?_⟩
    simp only [facts_append ne]
    exact ⟨fun d => nd ((early_append p ext _).mp d), ap, passed_append p ext,
      fun m => nm ((early_append p ext _).mp m)⟩
  · obtain ⟨-, nd, ap, p, nm⟩ := h
    refine ⟨nb, ?_⟩
    simp only [facts_append ne]
    exact ⟨fun d => nd ⟨(early_append p ext _).mp d.1, (early_append p ext _).mp d.2⟩, ap,
      passed_append p ext,
      fun m => nm ⟨(early_append p ext _).mp m.1, (early_append p ext _).mp m.2⟩⟩
  · obtain ⟨-, z, op⟩ := h
    refine ⟨nb, ?_⟩
    simp only [OperationsF, facts_append ne]
    exact ⟨z, operated_append op ext⟩

open Demos.ATC.Rescue (Outcome) in
/-- A return to available capability changes no finding of the four immediate duties and no
failed or unknown finding of the operations; it makes the capability now available. -/
theorem restored_keeps {rs : List (Act × UInt64)} (t : UInt64)
    (nb : ¬Broken (rs ++ [(.restored, t)])) (o : Outcome) :
    (Carriers (rs ++ [(.restored, t)]) o ↔ Carriers rs o) ∧
      (Content (rs ++ [(.restored, t)]) o ↔ Content rs o) ∧
      (Closure (rs ++ [(.restored, t)]) o ↔ Closure rs o) ∧
      (Inspector (rs ++ [(.restored, t)]) o ↔ Inspector rs o) ∧
      (Operations rs .failed → Operations (rs ++ [(.restored, t)]) .failed) ∧
      (Operations rs .unknown → Operations (rs ++ [(.restored, t)]) .unknown) ∧
      Available (rs ++ [(.restored, t)]) .met := by
  have nb' : ¬Broken rs := fun b => nb (broken_mono b _)
  have ne : rs ≠ [] := by
    rintro rfl
    exact nb ⟨by simp, fun ⟨bg, _⟩ => by simp [Begins] at bg⟩
  have fa := facts_snoc ne (.restored, t)
  have ea : ∀ q : Act → Bool, q .restored = false → q .due = false →
      (Early (rs ++ [(.restored, t)]) q ↔ Early rs q) := fun q hr hd => by
    rw [early_snoc rs _ q hd]
    simp [hr]
  have pa : Passed (rs ++ [(.restored, t)]) ↔ Passed rs := by
    simp [Passed, mem_kinds_snoc]
  have op : Operated (rs ++ [(.restored, t)]) ↔ Operated rs := by
    rw [operated_snoc]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases o <;> simp only [Carriers, Finding, Duty, fa, ea carrierDone rfl rfl,
      ea carrierMay rfl rfl, pa, nb, nb', not_false_eq_true, true_and]
  · cases o <;> simp only [Content, Finding, Duty, fa, ea contentDone rfl rfl,
      ea contentMay rfl rfl, pa, nb, nb', not_false_eq_true, true_and]
  · cases o <;> simp only [Closure, Finding, Duty, fa, ea closureDone rfl rfl,
      ea closureMay rfl rfl, pa, nb, nb', not_false_eq_true, true_and]
  · cases o <;> simp only [Inspector, Finding, Duty, fa, ea inspectorDone rfl rfl,
      ea inspectorMay rfl rfl, ea closureDone rfl rfl, ea closureMay rfl rfl, pa, nb, nb',
      not_false_eq_true, true_and]
  · rintro ⟨-, h⟩
    exact ⟨nb, by simpa only [OperationsF, fa, op] using h⟩
  · rintro ⟨-, h⟩
    exact ⟨nb, by simpa only [OperationsF, fa, op] using h⟩
  · exact ⟨nb, .inr (mem_kinds_snoc.mpr (.inr rfl))⟩

/-- An event of another change leaves the words of the change `k`. -/
theorem unrelated_event {k : UInt64} (hk : k ≠ 0) (es : List Event) (keys : ∀ e ∈ es, e.key ≠ 0)
    {e : Event} (he : e.key ≠ 0) (other : e.key ≠ k) :
    outageWords k (es ++ [e]) = outageWords k es := by
  rw [outage_fold hk _ (fun x m => by
      rcases List.mem_append.mp m with m | m
      · exact keys x m
      · rw [List.mem_singleton.mp m]; exact he),
    outage_fold hk es keys, recordOf_snoc]
  simp [other]

#print axioms run_spec
#print axioms findings_spec
#print axioms outage_fold
#print axioms outage_findings
#print axioms capability_word
#print axioms joint
#print axioms joint_necessity
#print axioms duties_persist
#print axioms restored_keeps
#print axioms unrelated_event

end Demos.ATC.Outage
