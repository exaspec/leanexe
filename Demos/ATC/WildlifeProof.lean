module

public import Demos.ATC.Wildlife

@[expose] public section

/-! Each call on words returns the specification's results for the words of every canonical row
and its malformed result for every other input, and the meaning of the specification's findings
in the terms of the request. -/

namespace Demos.ATC.Wildlife

/-! Codes. -/

theorem kand_code (a b : Evidence) : kand a.code b.code = (a.and b).code := by
  cases a <;> cases b <;> rfl

theorem kor_code (a b : Evidence) : kor a.code b.code = (a.or b).code := by
  cases a <;> cases b <;> rfl

theorem kand_one (e : Evidence) : kand e.code 1 = (Evidence.all [e]).code := by
  cases e <;> rfl

theorem kand_all (e : Evidence) (es : List Evidence) :
    kand e.code (Evidence.all es).code = (Evidence.all (e :: es)).code :=
  kand_code e _

theorem judged_code (e : Evidence) : judged e.code = e.finding.code := by
  cases e <;> rfl

theorem gate_code (e : Evidence) (f : Finding) : gate e.code f.code = (e.gate f).code := by
  cases e <;> rfl

theorem bit_code (f : Finding) : bit f.code = f.summary.bits := by
  cases f <;> rfl

theorem or_bits (a b : Summary) : (a.or b).bits = a.bits ||| b.bits := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  revert a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  decide +kernel

theorem bits_lt (s : Summary) : s.bits < 32 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := s
  revert a1 a2 a3 a4 a5
  decide +kernel

theorem code_lt (e : Evidence) : e.code.toNat < 4 := by
  cases e <;> decide

theorem evidence_le (e : Evidence) : e.code ≤ 3 := by
  cases e <;> decide

theorem due_code (d : Due) (now : UInt64) :
    due d.deadline d.act.status d.act.time now = (d.finding now).code := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t => by_cases h : t ≤ D <;> simp [due, Due.finding, Act.status, Act.time, h, Finding.code]
  | outstanding => by_cases h : now ≤ D <;> simp [due, Due.finding, Act.status, h, Finding.code]
  | _ => rfl

theorem check_code (d : Due) (ok : Evidence) (now : UInt64) :
    check d.deadline d.act.status d.act.time ok.code now = (d.check ok now).code := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [check, Due.check, Act.status, Act.time, h, Finding.code]
    · cases ok <;> by_cases h2 : now ≤ D <;>
        simp [check, Due.check, Act.status, Act.time, h, h2, Evidence.code, Finding.code]
  | outstanding =>
    by_cases h : now ≤ D <;> simp [check, due, Due.check, Due.finding, Act.status, h, Finding.code]
  | _ => rfl

theorem actOk_iff (a : Act) (now : UInt64) : actOk a.status a.time now = true ↔ a.Before now := by
  cases a <;> simp [actOk, Act.status, Act.time, Act.Before]
  exact decide_eq_true_iff

/-! Packed evidence words. -/

theorem pack_lt (cs : List Nat) (h : ∀ c ∈ cs, c < 4) : pack cs < 4 ^ cs.length := by
  induction cs with
  | nil => simp [pack]
  | cons c cs ih =>
    have hc := h c (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [pack, List.length_cons, Nat.pow_succ']
    omega

theorem pack_div (cs : List Nat) (h : ∀ c ∈ cs, c < 4) (k : Nat) (hk : k < cs.length) :
    pack cs / 4 ^ k % 4 = cs[k] := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    have hc := h c (by simp)
    cases k with
    | zero => simp [pack]; omega
    | succ k =>
      simp only [pack, List.getElem_cons_succ]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have e : (c + 4 * pack cs) / 4 = pack cs := by omega
      rw [e]
      exact ih (fun x hx => h x (by simp [hx])) k (by simpa using hk)

theorem codes_lt (es : List Evidence) : ∀ c ∈ es.map (fun e => e.code.toNat), c < 4 := by
  intro c hc
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
  exact code_lt e

theorem packed_toNat (es : List Evidence) (hl : es.length ≤ 32) :
    (packed es).toNat = pack (es.map fun e => e.code.toNat) := by
  unfold packed
  apply UInt64.toNat_ofNat_of_lt'
  have h := pack_lt _ (codes_lt es)
  have : 4 ^ (es.map fun e => e.code.toNat).length ≤ 4 ^ 32 :=
    Nat.pow_le_pow_right (by decide) (by simpa using hl)
  exact Nat.lt_of_lt_of_le h (Nat.le_trans this (by decide))

/-- Evidence `k` of a packed word. -/
theorem ev_packed (es : List Evidence) (hl : es.length ≤ 32) (k : Nat) (hk : k < es.length)
    (d : UInt64) (hd : d.toNat = 4 ^ k) : ev (packed es) d = es[k].code := by
  apply UInt64.toNat_inj.mp
  simp only [ev, UInt64.toNat_mod, UInt64.toNat_div, packed_toNat es hl, hd]
  rw [show UInt64.toNat 4 = 4 from rfl, pack_div _ (codes_lt es) k (by simpa using hk)]
  simp

theorem packed_lt (es : List Evidence) (hl : es.length ≤ 32) :
    (packed es).toNat < 4 ^ es.length := by
  rw [packed_toNat es hl]
  simpa using pack_lt _ (codes_lt es)

/-! Fields of the typed words. -/

theorem facts_ev (f : Facts) :
    ev f.word 1 = f.hazard.code ∧ ev f.word 4 = f.near.code ∧ ev f.word 16 = f.airCarrier.code ∧
      ev f.word 64 = f.multiple.code ∧ ev f.word 256 = f.damage.code ∧
      ev f.word 1024 = f.major.code ∧ ev f.word 4096 = f.ingestion.code ∧
      ev f.word 16384 = f.capable.code ∧ ev f.word 65536 = f.access.code := by
  have l : f.list.length ≤ 32 := by simp [Facts.list]
  have k : ∀ k, k < 9 → k < f.list.length := fun k h => by simpa [Facts.list] using h
  exact ⟨ev_packed f.list l 0 (k 0 (by decide)) 1 (by decide),
    ev_packed f.list l 1 (k 1 (by decide)) 4 (by decide),
    ev_packed f.list l 2 (k 2 (by decide)) 16 (by decide),
    ev_packed f.list l 3 (k 3 (by decide)) 64 (by decide),
    ev_packed f.list l 4 (k 4 (by decide)) 256 (by decide),
    ev_packed f.list l 5 (k 5 (by decide)) 1024 (by decide),
    ev_packed f.list l 6 (k 6 (by decide)) 4096 (by decide),
    ev_packed f.list l 7 (k 7 (by decide)) 16384 (by decide),
    ev_packed f.list l 8 (k 8 (by decide)) 65536 (by decide)⟩

theorem facts_lt (f : Facts) : f.word < 262144 := by
  have := packed_lt f.list (by simp [Facts.list])
  simp only [Facts.list, List.length_cons, List.length_nil] at this
  exact UInt64.lt_iff_toNat_lt.mpr this

theorem facts_words (f : Facts) :
    strikesOf f.word = f.strikes.code ∧ damagedOf f.word = f.damaged.code ∧
      ingestedOf f.word = f.ingested.code ∧ observedOf f.word = f.observed.code ∧
      eventOf f.word = f.event.code ∧
      kor (eventOf f.word) (observedOf f.word) = f.required.code ∧ trigger f.word = f.triggers := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := facts_ev f
  have s : strikesOf f.word = f.strikes.code := by
    simp only [strikesOf, h1, h2, h3, kand_code, Facts.strikes]
  have d : damagedOf f.word = f.damaged.code := by
    simp only [damagedOf, h1, h2, h4, h5, kand_code, Facts.damaged]
  have i : ingestedOf f.word = f.ingested.code := by
    simp only [ingestedOf, h1, h2, h6, kand_code, Facts.ingested]
  have o : observedOf f.word = f.observed.code := by
    simp only [observedOf, h1, h7, h8, kand_code, Facts.observed]
  have e : eventOf f.word = f.event.code := by
    simp only [eventOf, s, d, i, kor_code, Facts.event]
  have r : kor (eventOf f.word) (observedOf f.word) = f.required.code := by
    simp only [e, o, kor_code, Facts.required]
  refine ⟨s, d, i, o, e, r, ?_⟩
  unfold trigger Facts.triggers
  rw [r, s, d, i, o, e]

theorem assessment_ev (a : Assessment) :
    ev a.word 1 = a.authorized.code ∧ ev a.word 4 = a.biologist.code ∧
      ev a.word 16 = a.supervised.code ∧ ev a.word 64 = a.contents.analysis.code ∧
      ev a.word 256 = a.contents.species.code ∧ ev a.word 1024 = a.contents.numbers.code ∧
      ev a.word 4096 = a.contents.locations.code ∧ ev a.word 16384 = a.contents.movements.code ∧
      ev a.word 65536 = a.contents.daily.code ∧ ev a.word 262144 = a.contents.seasonal.code ∧
      ev a.word 1048576 = a.contents.attractants.code ∧
      ev a.word 4194304 = a.contents.hazards.code ∧
      ev a.word 16777216 = a.contents.measures.code := by
  let es := [a.authorized, a.biologist, a.supervised] ++ a.contents.list
  have l : es.length ≤ 32 := by simp [es, Contents.list]
  have k : ∀ k, k < 13 → k < es.length := fun k h => by simpa [es, Contents.list] using h
  exact ⟨ev_packed es l 0 (k 0 (by decide)) 1 (by decide),
    ev_packed es l 1 (k 1 (by decide)) 4 (by decide),
    ev_packed es l 2 (k 2 (by decide)) 16 (by decide),
    ev_packed es l 3 (k 3 (by decide)) 64 (by decide),
    ev_packed es l 4 (k 4 (by decide)) 256 (by decide),
    ev_packed es l 5 (k 5 (by decide)) 1024 (by decide),
    ev_packed es l 6 (k 6 (by decide)) 4096 (by decide),
    ev_packed es l 7 (k 7 (by decide)) 16384 (by decide),
    ev_packed es l 8 (k 8 (by decide)) 65536 (by decide),
    ev_packed es l 9 (k 9 (by decide)) 262144 (by decide),
    ev_packed es l 10 (k 10 (by decide)) 1048576 (by decide),
    ev_packed es l 11 (k 11 (by decide)) 4194304 (by decide),
    ev_packed es l 12 (k 12 (by decide)) 16777216 (by decide)⟩

theorem assessment_lt (a : Assessment) : a.word < 67108864 := by
  have := packed_lt ([a.authorized, a.biologist, a.supervised] ++ a.contents.list)
    (by simp [Contents.list])
  simp only [Contents.list, List.length_append, List.length_cons, List.length_nil] at this
  exact UInt64.lt_iff_toNat_lt.mpr this

theorem assessment_words (a : Assessment) :
    conductorOf a.word = a.conductor.code ∧
      contentsOf a.word = (Evidence.all a.contents.list).code ∧
      contentWord a.word = findings (a.contents.list.map Evidence.finding) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := assessment_ev a
  refine ⟨?_, ?_, ?_⟩
  · simp only [conductorOf, h0, h1, h2, kand_code, kor_code, Assessment.conductor]
  · simp only [contentsOf, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, kand_one, kand_all,
      Contents.list]
  · simp only [contentWord, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, judged_code, findings,
      Contents.list, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]

/-! Occurrences. -/

theorem quality_code (o : Occurrence) :
    (if o.assessment.cites == o.key then
        kand o.assessment.conductor.code (Evidence.all o.assessment.contents.list).code
      else 3) = o.quality.code := by
  unfold Occurrence.quality
  by_cases h : o.assessment.cites = o.key
  · rw [ite_eq_left (beq_iff_eq.mpr h), ite_eq_left h, kand_code]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    rfl

theorem findings_na (es : List Evidence) :
    findings (es.map fun _ => Finding.notApplicable) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, findings, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

theorem read_iff (r : Evidence) (a : Act) (cites key : UInt64) :
    (r.code == 1 && a.status == 2 && cites == key) = true ↔
      r = .yes ∧ (a.isDone = true ∧ cites = key) := by
  cases r <;> cases a <;> simp [Evidence.code, Act.status, Act.isDone]

theorem contents_code (r : Evidence) (a : Act) (cites key : UInt64) (es : List Evidence) :
    (if r.code == 1 && a.status == 2 && cites == key then findings (es.map Evidence.finding)
      else 0) =
      findings (es.map fun e =>
        if r = .yes ∧ (a.isDone = true ∧ cites = key) then e.finding else .notApplicable) := by
  by_cases h : r = .yes ∧ (a.isDone = true ∧ cites = key)
  · rw [ite_eq_left ((read_iff r a cites key).mpr h)]
    simp only [h, and_self, ↓reduceIte]
  · rw [ite_eq_right (fun c => h ((read_iff r a cites key).mp c))]
    simp only [h, ↓reduceIte, findings_na]

theorem submits_code (o : Occurrence) (s : UInt64) :
    (if o.assessment.due.act.status == 2 then
        (if o.assessment.cites == o.key && o.assessment.due.act.time ≤ s then 1 else 3)
      else if o.assessment.due.act.status == 0 then 0
      else 3) = (o.submits s).code := by
  unfold Occurrence.submits
  cases o.assessment.due.act with
  | done t =>
    by_cases hk : o.assessment.cites = o.key <;> by_cases ht : t ≤ s <;>
      simp [hk, ht, Act.status, Act.time, Evidence.code]
  | _ => rfl

theorem occurrenceOk_row (o : Occurrence) (now : UInt64) (h : o.Canonical now) :
    occurrenceOk o.facts.word o.action.act.status o.action.act.time o.consistent.code
      o.assessment.word o.assessment.due.act.status o.assessment.due.act.time
      o.assessment.submission.act.status o.assessment.submission.act.time now = true := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [occurrenceOk, (actOk_iff _ _).mpr h1, (actOk_iff _ _).mpr h2,
    (actOk_iff _ _).mpr h3, decide_eq_true (facts_lt o.facts),
    decide_eq_true (assessment_lt o.assessment), decide_eq_true (evidence_le o.consistent),
    Bool.and_self]

theorem occurrence_row (o : Occurrence) (now : UInt64) (h : o.Canonical now) :
    o.call now = o.results now := by
  unfold Occurrence.call occurrence
  rw [occurrenceOk_row o now h]
  simp only [↓reduceIte]
  obtain ⟨-, -, -, -, -, r, t⟩ := facts_words o.facts
  obtain ⟨c, a, w⟩ := assessment_words o.assessment
  rw [r, t, (facts_ev o.facts).1, c, a, w, quality_code, contents_code, submits_code, check_code,
    check_code, check_code, gate_code, gate_code, gate_code, bit_code, bit_code, bit_code,
    ← or_bits]
  rfl

/-! Plans. -/

theorem plan_ev (c : PlanContents) :
    ev c.word 1 = c.basis.code ∧
      ev c.word 4 = c.mitigation.code ∧
      ev c.word 16 = c.responsibility.code ∧
      ev c.word 64 = c.priorities.code ∧
      ev c.word 256 = c.targets.code ∧
      ev c.word 1024 = c.population.code ∧
      ev c.word 4096 = c.habitat.code ∧
      ev c.word 16384 = c.landUse.code ∧
      ev c.word 65536 = c.permits.code ∧
      ev c.word 262144 = c.copies.code ∧
      ev c.word 1048576 = c.resources.code ∧
      ev c.word 4194304 = c.personnel.code ∧
      ev c.word 16777216 = c.inspection.code ∧
      ev c.word 67108864 = c.controls.code ∧
      ev c.word 268435456 = c.communication.code ∧
      ev c.word 1073741824 = c.periodic.code ∧
      ev c.word 4294967296 = c.events.code ∧
      ev c.word 17179869184 = c.effectiveness.code ∧
      ev c.word 68719476736 = c.reevaluation.code ∧
      ev c.word 274877906944 = c.training.code ∧
      ev c.word 1099511627776 = c.trainer.code := by
  have l : c.list.length ≤ 32 := by simp [PlanContents.list]
  have k : ∀ k, k < 21 → k < c.list.length := fun k h => by simpa [PlanContents.list] using h
  exact ⟨ev_packed c.list l 0 (k 0 (by decide)) 1 (by decide),
    ev_packed c.list l 1 (k 1 (by decide)) 4 (by decide),
    ev_packed c.list l 2 (k 2 (by decide)) 16 (by decide),
    ev_packed c.list l 3 (k 3 (by decide)) 64 (by decide),
    ev_packed c.list l 4 (k 4 (by decide)) 256 (by decide),
    ev_packed c.list l 5 (k 5 (by decide)) 1024 (by decide),
    ev_packed c.list l 6 (k 6 (by decide)) 4096 (by decide),
    ev_packed c.list l 7 (k 7 (by decide)) 16384 (by decide),
    ev_packed c.list l 8 (k 8 (by decide)) 65536 (by decide),
    ev_packed c.list l 9 (k 9 (by decide)) 262144 (by decide),
    ev_packed c.list l 10 (k 10 (by decide)) 1048576 (by decide),
    ev_packed c.list l 11 (k 11 (by decide)) 4194304 (by decide),
    ev_packed c.list l 12 (k 12 (by decide)) 16777216 (by decide),
    ev_packed c.list l 13 (k 13 (by decide)) 67108864 (by decide),
    ev_packed c.list l 14 (k 14 (by decide)) 268435456 (by decide),
    ev_packed c.list l 15 (k 15 (by decide)) 1073741824 (by decide),
    ev_packed c.list l 16 (k 16 (by decide)) 4294967296 (by decide),
    ev_packed c.list l 17 (k 17 (by decide)) 17179869184 (by decide),
    ev_packed c.list l 18 (k 18 (by decide)) 68719476736 (by decide),
    ev_packed c.list l 19 (k 19 (by decide)) 274877906944 (by decide),
    ev_packed c.list l 20 (k 20 (by decide)) 1099511627776 (by decide)⟩

theorem plan_lt (c : PlanContents) : c.word < 4398046511104 := by
  have := packed_lt c.list (by simp [PlanContents.list])
  simp only [PlanContents.list, List.length_cons, List.length_nil] at this
  exact UInt64.lt_iff_toNat_lt.mpr this

theorem plan_words (c : PlanContents) :
    planAll c.word = (Evidence.all c.list).code ∧
      planWord c.word = findings (c.list.map Evidence.finding) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20⟩ := plan_ev c
  refine ⟨?_, ?_⟩
  · simp only [planAll, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, kand_one, kand_all,
      PlanContents.list]
  · simp only [planWord, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, judged_code,
      findings, PlanContents.list, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]

theorem det_code (p : Plan) :
    (if p.decision.status == 2 || p.decision.status == 3 then
        (if p.decisionCites != p.key then 4
          else afterSub p.assessed.status p.assessed.time p.decision.time p.decision.status)
      else p.decision.status) = p.determination.status := by
  obtain ⟨key, dec, dc, as, ci, co, su, ap, im, ma⟩ := p
  unfold Plan.determination Plan.after
  cases dec with
  | needed t =>
    by_cases h : dc = key
    · cases as with
      | done s =>
        by_cases h2 : s ≤ t <;>
          simp [h, h2, Decision.status, Decision.time, afterSub, Act.status, Act.time]
      | _ => simp [h, Decision.status, afterSub, Act.status]
    · simp [h, Decision.status]
  | notNeeded t =>
    by_cases h : dc = key
    · cases as with
      | done s =>
        by_cases h2 : s ≤ t <;>
          simp [h, h2, Decision.status, Decision.time, afterSub, Act.status, Act.time]
      | _ => simp [h, Decision.status, afterSub, Act.status]
    · simp [h, Decision.status]
  | _ => rfl

theorem det_needed (p : Plan) (d : UInt64) (h : p.determination = .needed d) :
    p.decision.time = d := by
  obtain ⟨key, dec, dc, as, ci, co, su, ap, im, ma⟩ := p
  unfold Plan.determination Plan.after at h
  cases dec with
  | needed t =>
    by_cases h1 : dc = key
    · cases as with
      | done s =>
        by_cases h2 : s ≤ t
        · simp [h1, h2] at h; exact h
        · simp [h1, h2] at h
      | _ => simp [h1] at h
    · simp [h1] at h
  | notNeeded t =>
    by_cases h1 : dc = key
    · cases as with
      | done s => by_cases h2 : s ≤ t <;> simp [h1, h2] at h
      | _ => simp [h1] at h
    · simp [h1] at h
  | _ => simp at h

theorem pgate_code (p : Plan) (F : UInt64 → Finding) :
    pgate p.determination.status p.assessed.status (F p.decision.time).code = (p.gate F).code := by
  unfold Plan.gate
  cases hd : p.determination with
  | needed d =>
    rw [det_needed p d hd]
    simp [Decision.status, pgate]
  | awaiting => cases p.assessed <;> simp [Decision.status, pgate, Act.status, Finding.code]
  | _ => simp [Decision.status, pgate, Finding.code]

theorem planQuality_code (p : Plan) :
    (if p.cites == p.key && decide (p.decision.time ≤ p.submission.act.time) then
        (Evidence.all p.contents.list).code
      else 3) = (p.quality p.decision.time).code := by
  unfold Plan.quality
  by_cases h : p.cites = p.key ∧ p.decision.time ≤ p.submission.act.time
  · rw [ite_eq_left (by simp [h.1, h.2]), ite_eq_left h]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    rfl

/-- The code of an approval state. -/
def Approval.status : Approval → UInt64
  | .unknown => 0
  | .awaited => 1
  | .approved _ => 2
  | .inconsistent => 3
  | .unsubmitted => 4

theorem approval_code (p : Plan) (d : UInt64) :
    approvalOf p.cites p.key d p.submission.act.status p.submission.act.time p.approval.status
        p.approval.time = (p.approvalState d).status ∧
      ∀ a, p.approvalState d = .approved a → p.approval.time = a := by
  obtain ⟨key, dec, dc, as, ci, co, ⟨sd, sa⟩, ap, im, ma⟩ := p
  dsimp only [Plan.approvalState]
  cases ap with
  | done a =>
    cases sa with
    | done s =>
      dsimp only [Act.status, Act.time]
      by_cases h : ci = key ∧ d ≤ s ∧ s ≤ a
      · simp [approvalOf, Approval.status, h.1, h.2.1, h.2.2]
      · have hc : (ci == key && decide (d ≤ s) && decide (s ≤ a)) = false := by
          cases hb : (ci == key && decide (d ≤ s) && decide (s ≤ a)) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
            exact absurd ⟨hb.1.1, hb.1.2, hb.2⟩ h
        simp only [approvalOf, ite_eq_right h, beq_self_eq_true, ↓reduceIte]
        rw [hc]
        exact ⟨rfl, fun _ h => by cases h⟩
    | _ => simp [approvalOf, Act.status, Act.time, Approval.status]
  | outstanding => cases sa <;> simp [approvalOf, Act.status, Act.time, Approval.status]
  | _ => simp [approvalOf, Act.status, Act.time, Approval.status]

theorem approvalFinding_code (x : Approval) : approvalFinding x.status = x.finding.code := by
  cases x <;> rfl

theorem notBy_code (sub : Act) (i : UInt64) :
    ((sub.status == 2 && decide (i < sub.time)) || sub.status == 1) = sub.notBy i := by
  cases sub with
  | done s =>
    show (((2 : UInt64) == 2 && decide (i < s)) || (2 : UInt64) == 1) = decide (i < s)
    cases decide (i < s) <;> rfl
  | _ => rfl

theorem afterApproval_code (x : Due) (ap : Approval) (atime : UInt64) (sub : Act) (now : UInt64)
    (ht : ∀ a, ap = .approved a → atime = a) :
    afterApproval x.deadline x.act.status x.act.time ap.status atime sub.status sub.time now =
      (x.afterApproval ap sub now).code := by
  obtain ⟨D, xa⟩ := x
  cases xa with
  | done i =>
    by_cases hl : D < i
    · simp [afterApproval, Due.afterApproval, Act.status, Act.time, hl, Finding.code]
    · unfold afterApproval Due.afterApproval
      simp only [show (Act.done i).status = 2 from rfl, show (Act.done i).time = i from rfl]
      rw [notBy_code sub i]
      simp only [beq_self_eq_true, ↓reduceIte, hl]
      by_cases hb : sub.notBy i
      · simp [hb, Finding.code]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        cases ap with
        | approved a =>
          rw [ht a rfl]
          by_cases h1 : a < i <;> by_cases h2 : a = i <;>
            simp [Approval.status, h1, h2, Finding.code]
        | _ => simp [Approval.status, Finding.code]
  | outstanding =>
    cases ap with
    | approved a =>
      by_cases h : now ≤ D <;>
        simp [afterApproval, Due.afterApproval, Act.status, Approval.status, h, Finding.code]
    | unsubmitted =>
      by_cases h : now ≤ D <;>
        simp [afterApproval, Due.afterApproval, Act.status, Approval.status, h, Finding.code]
    | _ => simp [afterApproval, Due.afterApproval, Act.status, Approval.status, Finding.code]
  | _ => simp [afterApproval, Due.afterApproval, Act.status, Finding.code]

theorem planRead_iff (p : Plan) :
    (p.determination.status == 2 && p.submission.act.status == 2 &&
        (p.cites == p.key && decide (p.decision.time ≤ p.submission.act.time))) = true ↔
      p.Recorded := by
  unfold Plan.Recorded
  cases hd : p.determination with
  | needed d =>
    have e := det_needed p d hd
    cases hs : p.submission.act with
    | done s =>
      simp only [Decision.status, Act.status, Act.time, e, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    | _ => simp [Decision.status, Act.status]
  | _ => simp [Decision.status]

theorem pcontents_code (p : Plan) :
    (if p.determination.status == 2 && p.submission.act.status == 2 &&
        (p.cites == p.key && decide (p.decision.time ≤ p.submission.act.time)) then
        findings (p.contents.list.map Evidence.finding)
      else 0) = findings p.contentFindings := by
  unfold Plan.contentFindings
  by_cases h : p.Recorded
  · rw [ite_eq_left ((planRead_iff p).mpr h)]
    simp only [h, ↓reduceIte]
  · rw [ite_eq_right (fun c => h ((planRead_iff p).mp c))]
    simp only [h, ↓reduceIte, findings_na]

theorem decision_ok (dec : Decision) (now : UInt64)
    (h : ∀ t, dec = .needed t ∨ dec = .notNeeded t → t ≤ now) :
    (decide (dec.status ≤ 4) && (dec.status == 2 || dec.status == 3 || dec.time == 0) &&
      decide (dec.time ≤ now)) = true := by
  cases dec with
  | needed t => simp [Decision.status, Decision.time, h t (.inl rfl)]
  | notNeeded t => simp [Decision.status, Decision.time, h t (.inr rfl)]
  | _ => simp [Decision.status, Decision.time]

theorem planOk_row (p : Plan) (now : UInt64) (h : p.Canonical now) :
    planOk p.decision.status p.decision.time p.assessed.status p.assessed.time p.contents.word
      p.submission.act.status p.submission.act.time p.approval.status p.approval.time
      p.implementation.act.status p.implementation.act.time p.manual.act.status
      p.manual.act.time now = true := by
  obtain ⟨h0, hb, h1, h2, h3, h4⟩ := h
  simp only [planOk, decision_ok p.decision now h0, (actOk_iff _ _).mpr hb,
    (actOk_iff _ _).mpr h1, (actOk_iff _ _).mpr h2, (actOk_iff _ _).mpr h3,
    (actOk_iff _ _).mpr h4, decide_eq_true (plan_lt p.contents), Bool.and_self]

theorem plan_row (p : Plan) (now : UInt64) (h : p.Canonical now) :
    p.call now = p.results now := by
  unfold Plan.call plan
  rw [planOk_row p now h]
  simp only [↓reduceIte]
  obtain ⟨a, w⟩ := plan_words p.contents
  have ac := approval_code p p.decision.time
  rw [det_code, a, w, planQuality_code, ac.1, approvalFinding_code, check_code,
    afterApproval_code _ _ _ _ _ ac.2, afterApproval_code _ _ _ _ _ ac.2, pcontents_code,
    pgate_code p (fun d => p.submission.check (p.quality d) now),
    pgate_code p (fun d => (p.approvalState d).finding),
    pgate_code p (fun d => p.implementation.afterApproval (p.approvalState d) p.submission.act now),
    pgate_code p (fun d => p.manual.afterApproval (p.approvalState d) p.submission.act now),
    bit_code, bit_code, bit_code, bit_code, ← or_bits, ← or_bits, ← or_bits]
  rfl

/-! Reviews and composition. -/

theorem review_ev (r : Review) :
    ev r.word 1 = r.effectiveness.code ∧ ev r.word 4 = r.reevaluation.code := by
  have l : [r.effectiveness, r.reevaluation].length ≤ 32 := by simp
  exact ⟨ev_packed _ l 0 (by simp) 1 (by decide), ev_packed _ l 1 (by simp) 4 (by decide)⟩

theorem review_lt (r : Review) : r.word < 16 := by
  have := packed_lt [r.effectiveness, r.reevaluation] (by simp)
  simp only [List.length_cons, List.length_nil] at this
  exact UInt64.lt_iff_toNat_lt.mpr this

theorem review_words (r : Review) (key : UInt64) :
    (if r.cites == key then coverageOf r.word else 3) = (r.quality key).code ∧
      coverageWord r.word = findings ([r.effectiveness, r.reevaluation].map Evidence.finding) := by
  obtain ⟨h0, h1⟩ := review_ev r
  refine ⟨?_, ?_⟩
  · unfold Review.quality
    by_cases h : r.cites = key
    · rw [ite_eq_left (beq_iff_eq.mpr h), ite_eq_left h, coverageOf, h0, h1, kand_code]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
      rfl
  · simp only [coverageWord, h0, h1, judged_code, findings, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil]

theorem coverage_code (r : Review) (key : UInt64) :
    (if r.due.act.status == 2 && r.cites == key then
        findings ([r.effectiveness, r.reevaluation].map Evidence.finding)
      else 0) = findings (r.coverage key) := by
  unfold Review.coverage
  have hc : (r.due.act.status == 2 && r.cites == key) = true ↔
      (r.due.act.isDone = true ∧ r.cites = key) := by
    cases r.due.act <;> simp [Act.status, Act.isDone]
  by_cases h : r.due.act.isDone = true ∧ r.cites = key
  · rw [ite_eq_left (hc.mpr h)]
    simp only [h, and_self, ↓reduceIte]
  · rw [ite_eq_right (fun c => h (hc.mp c))]
    simp only [h, ↓reduceIte, findings_na]

theorem chainOk_words (c : Chain) : chainOk c.words.1 c.words.2.1 c.words.2.2 = true := by
  unfold Chain.words chainOk
  cases c.next <;> simp [Next.words, decide_eq_true (bits_lt c.seen)]

theorem reviewOk_row (r : Review) (now : UInt64) (h : r.Canonical now) :
    reviewOk r.word r.start r.due.deadline r.due.act.status r.due.act.time now = true := by
  obtain ⟨hs, ha⟩ := h
  have h1 : actOk r.due.act.status r.due.act.time now = true :=
    (actOk_iff _ _).mpr fun t e => (ha t e).2
  have h2 : (r.due.act.status != 2 || decide (r.start ≤ r.due.act.time)) = true := by
    cases e : r.due.act <;> simp [Act.status, Act.time]
    exact decide_eq_true (ha _ e).1
  simp only [reviewOk, h1, h2, decide_eq_true (review_lt r), decide_eq_true hs, Bool.and_self]

theorem counted_code (d : Due) (ok : Evidence) :
    (if d.act.status == 2 && ok.code == 1 then d.act.time else 0) =
        (Next.after (d.counted ok)).words.1 ∧
      (if d.act.status == 2 && ok.code == 1 then (1 : UInt64) else 2) =
        (Next.after (d.counted ok)).words.2 := by
  unfold Due.counted
  cases d.act <;> cases ok <;> simp [Act.status, Act.time, Evidence.code, Next.words, Next.after]

theorem broken_code (r : Review) (c : Chain) (x : UInt64) :
    (if (c.words.2.1 == 1 && r.start != c.words.1) || c.words.2.1 == 2 then 6 else x) =
      if r.Broken c then Finding.inconsistent.code else x := by
  obtain ⟨nx, seen⟩ := c
  cases nx with
  | start => simp [Chain.words, Next.words, Review.Broken]
  | expect e =>
    by_cases h : r.start = e <;> simp [Chain.words, Next.words, Review.Broken, h, Finding.code]
  | closed => simp [Chain.words, Next.words, Review.Broken, Finding.code]

theorem periodic_row (r : Review) (key : UInt64) (c : Chain) (now : UInt64)
    (h : r.Canonical now) : r.call key c now = r.results key c now := by
  unfold Review.call periodic
  rw [chainOk_words c, reviewOk_row r now h]
  simp only [Bool.and_self, ↓reduceIte]
  obtain ⟨q, w⟩ := review_words r key
  rw [q, w, coverage_code, check_code, broken_code, (counted_code _ _).1, (counted_code _ _).2]
  have hf : (if r.Broken c then Finding.inconsistent.code
      else (r.due.check (r.quality key) now).code) = (r.finding key c now).code := by
    unfold Review.finding
    by_cases hb : r.Broken c <;> simp [hb]
  rw [hf, bit_code, show c.words.2.2 = c.seen.bits from rfl, ← or_bits]
  rfl

theorem event_row (e : EventReview) (now : UInt64) (h : e.review.Canonical now) :
    e.call now = e.results now := by
  unfold EventReview.call event
  rw [reviewOk_row e.review now h]
  simp only [decide_eq_true (facts_lt e.facts), decide_eq_true (evidence_le e.inForce),
    Bool.and_self, ↓reduceIte]
  obtain ⟨q, w⟩ := review_words e.review e.key
  rw [(facts_words e.facts).2.2.2.2.1, kand_code, q, w, check_code, gate_code, bit_code]
  have ha : (e.facts.event.and e.inForce) = e.applies := rfl
  have hc : (if (e.applies).code == 1 && e.review.due.act.status == 2 && e.review.cites == e.key
      then findings ([e.review.effectiveness, e.review.reevaluation].map Evidence.finding)
      else 0) = findings e.coverage := by
    unfold EventReview.coverage
    by_cases hy : e.applies = .yes
    · simp only [hy, ↓reduceIte]
      rw [← coverage_code]
      simp [Evidence.code]
    · have : (e.applies.code == 1) = false := by
        cases hx : e.applies <;> simp_all [Evidence.code]
      simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hy, findings,
        List.foldr_cons, List.foldr_nil, Finding.code]
      rfl
  rw [ha, hc]
  rfl

theorem tally_row (t : Tally) (key : UInt64) (s : Summary) : t.call key s = t.results key s := by
  unfold Tally.call combine Tally.results Tally.add Tally.wordsOr Tally.words
  cases t.last with
  | none =>
    simp [tallyOk, decide_eq_true (bits_lt t.seen), decide_eq_true (bits_lt s), or_bits]
  | some l =>
    by_cases h : l < key <;> simp [tallyOk, h, decide_eq_true (bits_lt t.seen),
      decide_eq_true (bits_lt s), or_bits]

/-! Decoding words. -/

theorem below {n : Nat} {P : UInt64 → Prop} (all : ∀ m, m < n → P (UInt64.ofNat m)) {w : UInt64}
    (h : w.toNat < n) : P w := by
  have e := all w.toNat h
  rwa [UInt64.ofNat_toNat] at e

theorem toNat_lt {w b : UInt64} (h : w ≤ b) : w.toNat < b.toNat + 1 :=
  Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp h)

def evidenceOf (w : UInt64) : Evidence :=
  if w == 0 then .unknown else if w == 1 then .yes else if w == 2 then .no else .inconsistent

theorem evidenceOf_code {w : UInt64} (h : w ≤ 3) : (evidenceOf w).code = w :=
  below (P := fun w => (evidenceOf w).code = w) (n := 4) (by decide +kernel) (toNat_lt h)

theorem ev_le (w d : UInt64) : ev w d ≤ 3 := by
  unfold ev
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_mod]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem pack_divs (x b : Nat) (ds : List UInt64) (hb : 0 < b)
    (hd : ∀ k (h : k < ds.length), ds[k].toNat = b * 4 ^ k) :
    pack (ds.map fun d => x / d.toNat % 4) = x / b % 4 ^ ds.length := by
  induction ds generalizing b with
  | nil => simp [pack, Nat.mod_one]
  | cons d ds ih =>
    have h0 : d.toNat = b := by
      have := hd 0 (by simp)
      simpa using this
    have ih' := ih (4 * b) (by omega) fun k h => by
      have := hd (k + 1) (by simpa using h)
      simp only [List.getElem_cons_succ] at this
      rw [this, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm b 4]
    simp only [List.map_cons, pack, List.length_cons]
    rw [ih', h0, Nat.pow_succ', Nat.mul_comm 4 b, ← Nat.div_div_eq_div_mul, Nat.mod_mul]

theorem packed_fields (w : UInt64) (ds : List UInt64) (hl : ds.length ≤ 32)
    (hd : ∀ k (h : k < ds.length), ds[k].toNat = 4 ^ k) (hw : w.toNat < 4 ^ ds.length) :
    packed (ds.map fun d => evidenceOf (ev w d)) = w := by
  apply UInt64.toNat_inj.mp
  rw [packed_toNat _ (by simpa using hl), List.map_map]
  have e : ds.map ((fun e => e.code.toNat) ∘ fun d => evidenceOf (ev w d)) =
      ds.map fun d => w.toNat / d.toNat % 4 := by
    apply List.map_congr_left
    intro d _
    show (evidenceOf (ev w d)).code.toNat = _
    rw [evidenceOf_code (ev_le w d)]
    simp [ev, UInt64.toNat_mod, UInt64.toNat_div]
  rw [e, pack_divs w.toNat 1 ds (by decide) (by simpa using hd), Nat.div_one,
    Nat.mod_eq_of_lt hw]

def factsOf (w : UInt64) : Facts :=
  ⟨evidenceOf (ev w 1), evidenceOf (ev w 4), evidenceOf (ev w 16), evidenceOf (ev w 64),
    evidenceOf (ev w 256), evidenceOf (ev w 1024), evidenceOf (ev w 4096),
    evidenceOf (ev w 16384), evidenceOf (ev w 65536)⟩

theorem factsOf_word {w : UInt64} (h : w < 262144) : (factsOf w).word = w :=
  packed_fields w [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536] (by decide) (by decide)
    (by simpa using UInt64.lt_iff_toNat_lt.mp h)

def assessmentOf (cites q : UInt64) (due submission : Due) : Assessment :=
  ⟨cites, evidenceOf (ev q 1), evidenceOf (ev q 4), evidenceOf (ev q 16),
    ⟨evidenceOf (ev q 64), evidenceOf (ev q 256), evidenceOf (ev q 1024), evidenceOf (ev q 4096),
     evidenceOf (ev q 16384), evidenceOf (ev q 65536), evidenceOf (ev q 262144),
     evidenceOf (ev q 1048576), evidenceOf (ev q 4194304), evidenceOf (ev q 16777216)⟩,
    due, submission⟩

theorem assessmentOf_word {cites q : UInt64} {due submission : Due} (h : q < 67108864) :
    (assessmentOf cites q due submission).word = q :=
  packed_fields q
    [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216]
    (by decide) (by decide) (by simpa using UInt64.lt_iff_toNat_lt.mp h)

def planContentsOf (w : UInt64) : PlanContents :=
  ⟨evidenceOf (ev w 1), evidenceOf (ev w 4), evidenceOf (ev w 16), evidenceOf (ev w 64),
   evidenceOf (ev w 256), evidenceOf (ev w 1024), evidenceOf (ev w 4096), evidenceOf (ev w 16384),
   evidenceOf (ev w 65536), evidenceOf (ev w 262144), evidenceOf (ev w 1048576),
   evidenceOf (ev w 4194304), evidenceOf (ev w 16777216), evidenceOf (ev w 67108864),
   evidenceOf (ev w 268435456), evidenceOf (ev w 1073741824), evidenceOf (ev w 4294967296),
   evidenceOf (ev w 17179869184), evidenceOf (ev w 68719476736), evidenceOf (ev w 274877906944),
   evidenceOf (ev w 1099511627776)⟩

theorem planContentsOf_word {w : UInt64} (h : w < 4398046511104) : (planContentsOf w).word = w :=
  packed_fields w
    [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864,
     268435456, 1073741824, 4294967296, 17179869184, 68719476736, 274877906944, 1099511627776]
    (by decide) (by decide) (by simpa using UInt64.lt_iff_toNat_lt.mp h)

def reviewOf (cites c start : UInt64) (due : Due) : Review :=
  ⟨cites, evidenceOf (ev c 1), evidenceOf (ev c 4), start, due⟩

theorem reviewOf_word {cites c start : UInt64} {due : Due} (h : c < 16) :
    (reviewOf cites c start due).word = c :=
  packed_fields c [1, 4] (by decide) (by decide) (by simpa using UInt64.lt_iff_toNat_lt.mp h)

theorem five_cases {w : UInt64} (h : w ≤ 4) : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 :=
  below (P := fun w => w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) (n := 5) (by decide +kernel)
    (toNat_lt h)

def actOf (s t : UInt64) : Act :=
  if s == 0 then .unknown else if s == 1 then .outstanding else if s == 2 then .done t
  else .inconsistent

theorem actOf_words {s t now : UInt64} (h : actOk s t now = true) :
    (actOf s t).status = s ∧ (actOf s t).time = t ∧ (actOf s t).Before now := by
  simp only [actOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨le, z⟩, tn⟩ := h
  rcases five_cases (UInt64.le_trans le (by decide)) with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [actOf] at e⟩
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [actOf] at e⟩
  · exact ⟨rfl, rfl, fun u e => by simp [actOf] at e; rw [← e]; exact tn⟩
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [actOf] at e⟩
  · exact absurd le (by decide)

def decisionOf (s t : UInt64) : Decision :=
  if s == 0 then .unknown else if s == 1 then .awaiting else if s == 2 then .needed t
  else if s == 3 then .notNeeded t else .inconsistent

theorem decisionOf_words {s t now : UInt64}
    (h : (decide (s ≤ 4) && (s == 2 || s == 3 || t == 0) && decide (t ≤ now)) = true) :
    (decisionOf s t).status = s ∧ (decisionOf s t).time = t ∧
      ∀ u, decisionOf s t = .needed u ∨ decisionOf s t = .notNeeded u → u ≤ now := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨le, z⟩, tn⟩ := h
  rcases five_cases le with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [decisionOf] at e⟩
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [decisionOf] at e⟩
  · exact ⟨rfl, rfl, fun u e => by simp [decisionOf] at e; rw [← e]; exact tn⟩
  · exact ⟨rfl, rfl, fun u e => by simp [decisionOf] at e; rw [← e]; exact tn⟩
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [decisionOf] at e⟩

def summaryOf (w : UInt64) : Summary :=
  ⟨w &&& 1 != 0, w &&& 2 != 0, w &&& 4 != 0, w &&& 8 != 0, w &&& 16 != 0⟩

theorem summaryOf_bits {w : UInt64} (h : w < 32) : (summaryOf w).bits = w :=
  below (P := fun w => (summaryOf w).bits = w) (n := 32) (by decide +kernel)
    (UInt64.lt_iff_toNat_lt.mp h)

def chainOf (e k w : UInt64) : Chain :=
  ⟨if k == 1 then .expect e else if k == 2 then .closed else .start, summaryOf w⟩

def tallyOf (e k w : UInt64) : Tally := ⟨if k == 1 then some e else none, summaryOf w⟩

theorem chainOf_words {e k w : UInt64} (h : chainOk e k w = true) :
    (chainOf e k w).words = (e, k, w) := by
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨kl, ke⟩, hw⟩ := h
  rcases five_cases (UInt64.le_trans kl (by decide)) with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : e = 0 := by simpa using ke
    simp [chainOf, Chain.words, Next.words, summaryOf_bits hw]
  · simp [chainOf, Chain.words, Next.words, summaryOf_bits hw]
  · obtain rfl : e = 0 := by simpa using ke
    simp [chainOf, Chain.words, Next.words, summaryOf_bits hw]
  all_goals exact absurd kl (by decide)

theorem tallyOf_words {e k w : UInt64} (h : tallyOk e k w = true) :
    (tallyOf e k w).words = (e, k, w) := by
  simp only [tallyOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨kl, ke⟩, hw⟩ := h
  rcases five_cases (UInt64.le_trans kl (by decide)) with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : e = 0 := by simpa using ke
    simp [tallyOf, Tally.words, summaryOf_bits hw]
  · simp [tallyOf, Tally.words, summaryOf_bits hw]
  all_goals exact absurd kl (by decide)

/-! Malformed words. -/

/-- Words that are the words of no canonical occurrence give 0, 7, 7, 0, 7, 32, and 32. -/
theorem occurrence_malformed {key facts deadline status time consistent cites quality adeadline
    astatus atime sdeadline sstatus stime now : UInt64}
    (none : ¬ ∃ o : Occurrence, o.Canonical now ∧ o.words = [key, facts, deadline, status, time,
      consistent, cites, quality, adeadline, astatus, atime, sdeadline, sstatus, stime]) :
    occurrence key facts deadline status time consistent cites quality adeadline astatus atime
      sdeadline sstatus stime now = (0, 7, 7, 0, 7, 32, 32) := by
  unfold occurrence
  split
  · rename_i ok
    exfalso
    simp only [occurrenceOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hf, ha⟩, hc⟩, hq⟩, haa⟩, hs⟩ := ok
    obtain ⟨a1, a2, a3⟩ := actOf_words ha
    obtain ⟨b1, b2, b3⟩ := actOf_words haa
    obtain ⟨c1, c2, c3⟩ := actOf_words hs
    apply none
    refine ⟨⟨key, 0, factsOf facts, ⟨deadline, actOf status time⟩, evidenceOf consistent,
      assessmentOf cites quality ⟨adeadline, actOf astatus atime⟩ ⟨sdeadline, actOf sstatus stime⟩⟩,
      ⟨a3, b3, c3⟩, ?_⟩
    simp only [Occurrence.words, factsOf_word hf, assessmentOf_word hq]
    simp only [assessmentOf]
    rw [evidenceOf_code hc, a1, a2, b1, b2, c1, c2]
  · rfl

/-- Words that are the words of no canonical plan row give 7, 7, 7, 7, 7, 0, and 32. -/
theorem plan_malformed {key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus
    stime astatus atime ideadline istatus itime mdeadline mstatus mtime now : UInt64}
    (none : ¬ ∃ p : Plan, p.Canonical now ∧ p.words = [key, dstatus, dtime, dcites, bstatus, btime,
      cites, contents, sdeadline, sstatus, stime, astatus, atime, ideadline, istatus, itime,
      mdeadline, mstatus, mtime]) :
    plan key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus stime astatus atime
      ideadline istatus itime mdeadline mstatus mtime now = (7, 7, 7, 7, 7, 0, 32) := by
  unfold plan
  split
  · rename_i ok
    exfalso
    simp only [planOk, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, hb⟩, hc⟩, hs⟩, ha⟩, hi⟩, hm⟩ := ok
    have hd : (decide (dstatus ≤ 4) && (dstatus == 2 || dstatus == 3 || dtime == 0) &&
        decide (dtime ≤ now)) = true := by simp only [Bool.and_eq_true]; exact ⟨⟨d1, d2⟩, d3⟩
    obtain ⟨e1, e2, e3⟩ := decisionOf_words hd
    obtain ⟨b1, b2, b3⟩ := actOf_words hb
    obtain ⟨s1, s2, s3⟩ := actOf_words hs
    obtain ⟨a1, a2, a3⟩ := actOf_words ha
    obtain ⟨i1, i2, i3⟩ := actOf_words hi
    obtain ⟨m1, m2, m3⟩ := actOf_words hm
    have hc' : contents < 4398046511104 := by simpa using hc
    apply none
    refine ⟨⟨key, decisionOf dstatus dtime, dcites, actOf bstatus btime, cites,
      planContentsOf contents, ⟨sdeadline, actOf sstatus stime⟩, actOf astatus atime,
      ⟨ideadline, actOf istatus itime⟩, ⟨mdeadline, actOf mstatus mtime⟩⟩,
      ⟨e3, b3, s3, a3, i3, m3⟩, ?_⟩
    simp only [Plan.words, planContentsOf_word hc']
    rw [e1, e2, b1, b2, s1, s2, a1, a2, i1, i2, m1, m2]
  · rfl

/-- Words that are the words of no canonical chain state and review give the state 0, 0, 32,
the finding 7, and 0. -/
theorem periodic_malformed {e k w key cites coverage start deadline status time now : UInt64}
    (none : ¬ ∃ (r : Review) (c : Chain), r.Canonical now ∧ c.words = (e, k, w) ∧
      r.words = [cites, coverage, start, deadline, status, time]) :
    periodic e k w key cites coverage start deadline status time now = (0, 0, 32, 7, 0) := by
  unfold periodic
  split
  · rename_i ok
    exfalso
    simp only [reviewOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
      ne_eq] at ok
    obtain ⟨hc, ⟨⟨hv, hsd⟩, ho⟩, hst⟩ := ok
    obtain ⟨a1, a2, a3⟩ := actOf_words ho
    apply none
    refine ⟨reviewOf cites coverage start ⟨deadline, actOf status time⟩, chainOf e k w,
      ⟨hsd, fun u hu => ⟨?_, a3 u hu⟩⟩, chainOf_words hc, ?_⟩
    · have hu' : actOf status time = .done u := hu
      have : status = 2 := by rw [← a1, hu']; rfl
      rcases hst with n | le
      · exact absurd this n
      · have : time = u := by rw [← a2, hu']; rfl
        rw [← this]
        exact le
    · simp only [Review.words, reviewOf_word hv]
      simp only [reviewOf]
      rw [a1, a2]
  · rfl

/-- Words that are the words of no canonical event review give 7, 7, 0, and 32. -/
theorem event_malformed {key facts inForce cites coverage start deadline status time now : UInt64}
    (none : ¬ ∃ e : EventReview, e.review.Canonical now ∧ e.words = [key, facts, inForce, cites,
      coverage, start, deadline, status, time]) :
    event key facts inForce cites coverage start deadline status time now = (7, 7, 0, 32) := by
  unfold event
  split
  · rename_i ok
    exfalso
    simp only [reviewOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
      ne_eq] at ok
    obtain ⟨⟨hf, hi⟩, ⟨⟨hv, hsd⟩, ho⟩, hst⟩ := ok
    obtain ⟨a1, a2, a3⟩ := actOf_words ho
    apply none
    refine ⟨⟨key, factsOf facts, evidenceOf inForce,
      reviewOf cites coverage start ⟨deadline, actOf status time⟩⟩,
      ⟨hsd, fun u hu => ⟨?_, a3 u hu⟩⟩, ?_⟩
    · have hu' : actOf status time = .done u := hu
      have : status = 2 := by rw [← a1, hu']; rfl
      rcases hst with n | le
      · exact absurd this n
      · have : time = u := by rw [← a2, hu']; rfl
        rw [← this]
        exact le
    · simp only [EventReview.words, factsOf_word hf, reviewOf_word hv]
      simp only [reviewOf]
      rw [evidenceOf_code hi, a1, a2]
  · rfl

/-- Words that are the words of no composition and summary give 0, 0, 32. -/
theorem combine_malformed {last known seen key bits : UInt64}
    (none : ¬ ∃ (t : Tally) (s : Summary), t.words = (last, known, seen) ∧ s.bits = bits) :
    combine last known seen key bits = (0, 0, 32) := by
  unfold combine
  split
  · rename_i ok
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hc, hb⟩, -⟩ := ok
    exact none ⟨tallyOf last known seen, summaryOf bits, tallyOf_words hc, summaryOf_bits hb⟩
  · rfl

end Demos.ATC.Wildlife
