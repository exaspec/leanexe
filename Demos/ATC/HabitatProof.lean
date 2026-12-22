module

public import Demos.ATC.Habitat

@[expose] public section

/-! The calls of `Demos/ATC/Habitat.lean` on the words of typed values, and the host procedure:
on every episode of canonical rows, `planLinkWord`, `eventLinkWord`, and `chainLinkWord` are the
words of `Episode.planLinks`, `Episode.eventLinks`, and `Episode.chainLinks`, and `host` gives the
words of `Episode.summary`. -/

namespace Demos.ATC.Habitat

open Demos.ATC.Wildlife

/-! Codes. -/

theorem actWords_act (a : Act) : actWords a.status a.time = true := by
  cases a <;> rfl

theorem act_words_eq (a b : Act) :
    (a.status == b.status && a.time == b.time) = true ↔ a = b := by
  cases a <;> cases b <;> simp [Act.status, Act.time]

theorem evidenceOf_code' (e : Evidence) : evidenceOf e.code = e := by cases e <;> rfl

theorem factsOf_facts (f : Facts) : factsOf f.word = f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := facts_ev f
  unfold factsOf
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [evidenceOf_code']

theorem facts_word_eq (a b : Facts) : (a.word == b.word) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have : a.word ≠ b.word := fun e => h (by rw [← factsOf_facts a, e, factsOf_facts b])
    simp [this, h]

theorem triggers_lt (f : Facts) : f.triggers < 4096 ∧ f.triggers % 4 = f.required.code := by
  have h0 := code_lt f.required
  have h1 := code_lt f.strikes
  have h2 := code_lt f.damaged
  have h3 := code_lt f.ingested
  have h4 := code_lt f.observed
  have h5 := code_lt f.event
  unfold Facts.triggers
  constructor
  · rw [UInt64.lt_iff_toNat_lt]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    omega
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    omega

theorem code_two (e : Evidence) : (e.code == 2) = (e == .no) := by cases e <;> rfl

theorem agrees_code (c p : Evidence) : agrees c.code p.code = (c.agrees p).bits := by
  cases c <;> cases p <;> rfl

/-! The force of a plan. -/

theorem force_plan (p : Plan) :
    force p.determination.status p.implementation.act.status p.implementation.act.time =
      (forceStatus p.force, forceTime p.force) := by
  unfold Plan.force
  generalize p.determination = d
  generalize p.implementation.act = a
  cases d <;> cases a <;> rfl

theorem forceOf_plan (p : Plan) (now : UInt64) (h : p.Canonical now) :
    forceOf p now = (forceStatus p.force, forceTime p.force) := by
  unfold forceOf
  rw [plan_row p now h]
  exact force_plan p

theorem forceAt_code (acc : Evidence) (f : Force) (t : UInt64) :
    forceAt acc.code (forceStatus f) (forceTime f) t = ((f.at t).or acc).code := by
  cases f with
  | since i =>
    unfold forceAt
    by_cases h : i ≤ t <;> cases acc <;> simp [forceStatus, forceTime, atTime, either, Force.at,
      Evidence.or, Evidence.code, h]
  | _ => cases acc <;> rfl

theorem plansAt_code (e : Episode) (now t : UInt64) (hp : ∀ p ∈ e.plans, p.Canonical now) :
    plansAt e now t = (e.inForceAt t).code := by
  unfold plansAt Episode.inForceAt
  revert hp
  generalize e.plans = ps
  intro hp
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons]
    rw [ih (fun q m => hp q (.tail _ m)), forceOf_plan p now (hp p (.head _)), forceAt_code]

/-! Searches and claims. -/

/-- The search state of an optional capture: not found, or found with three words. -/
def Search.of : Option (UInt64 × UInt64 × UInt64) → Search
  | none => (0, 0, 0, 0)
  | some (x, y, z) => (1, x, y, z)

/-- A search finds the first row with the key and captures its words. -/
theorem seek_fold {α : Type} (xs : List α) (key : UInt64) (k x y z : α → UInt64) :
    xs.foldl (fun s a => seekStep key (k a) (x a) (y a) (z a) s) (0, 0, 0, 0) =
      Search.of ((xs.find? fun a => k a == key).map fun a => (x a, y a, z a)) := by
  have found : ∀ (ys : List α) (w : UInt64 × UInt64 × UInt64),
      ys.foldl (fun s a => seekStep key (k a) (x a) (y a) (z a) s) (1, w) = (1, w) := by
    intro ys w
    induction ys with
    | nil => rfl
    | cons a ys ih => simp only [List.foldl_cons]; exact ih
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, List.find?_cons]
    by_cases h : k a == key
    · simp only [seekStep, seek, h, ite_true]
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
      exact found xs (x a, y a, z a)
    · have h' : (k a == key) = false := by simpa using h
      simp only [seekStep, seek, h', beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      exact ih

/-- A reverse link ends at 0 when some candidate qualifies and at 16 otherwise. -/
theorem claim_fold {α : Type} (xs : List α) (q : α → Bool) (step : UInt64 → α → UInt64)
    (h0 : ∀ a ∈ xs, step 0 a = 0) (h16 : ∀ a ∈ xs, step 16 a = if q a then 0 else 16) :
    xs.foldl step 16 = if xs.any q then 0 else 16 := by
  have zero : ∀ ys : List α, (∀ a ∈ ys, step 0 a = 0) → ys.foldl step 0 = 0 := by
    intro ys h
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.foldl_cons]
      rw [h a (.head _)]
      exact ih fun b m => h b (.tail _ m)
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [h16 a (.head _)]
    by_cases hq : q a
    · simp only [hq, ↓reduceIte, Bool.true_or]
      exact zero xs fun b m => h0 b (.tail _ m)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ih (fun b m => h0 b (.tail _ m)) (fun b m => h16 b (.tail _ m))

/-! Unions. -/

theorem or_assoc' (a b c : Summary) : (a.or b).or c = a.or (b.or c) := by
  obtain ⟨_, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _⟩ := b
  obtain ⟨_, _, _, _, _⟩ := c
  simp [Summary.or, Bool.or_assoc]

theorem empty_or (a : Summary) : Summary.empty.or a = a := by
  obtain ⟨_, _, _, _, _⟩ := a
  simp [Summary.or, Summary.empty]

theorem or_empty (a : Summary) : a.or Summary.empty = a := by
  obtain ⟨_, _, _, _, _⟩ := a
  simp [Summary.or, Summary.empty]

theorem unite_bits (a b : Summary) : unite a.bits b.bits = (a.or b).bits := by
  have ha := bits_lt a
  have hb := bits_lt b
  simp [unite, ha, hb, or_bits]

theorem union_append (as bs : List Summary) :
    Summary.union (as ++ bs) = (Summary.union as).or (Summary.union bs) := by
  induction as with
  | nil => simp [Summary.union, empty_or]
  | cons a as ih =>
    simp only [Summary.union, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, or_assoc']

theorem uniteAll_union (ss : List Summary) :
    uniteAll (ss.map Summary.bits) = (Summary.union ss).bits := by
  have gen : ∀ (acc : Summary) (ss : List Summary),
      (ss.map Summary.bits).foldl unite acc.bits = (acc.or (Summary.union ss)).bits := by
    intro acc ss
    induction ss generalizing acc with
    | nil => simp [Summary.union, or_empty]
    | cons s ss ih =>
      simp only [List.map_cons, List.foldl_cons, Summary.union, List.foldr_cons] at ih ⊢
      rw [unite_bits, ih, or_assoc']
  have := gen Summary.empty ss
  rw [empty_or] at this
  exact this

theorem empty_bits : Summary.empty.bits = 0 := rfl

theorem unknownOnly_bits : Summary.unknownOnly.bits = 8 := rfl

theorem inconsistentOnly_bits : Summary.inconsistentOnly.bits = 16 := rfl

theorem forceStatus_le (f : Force) : forceStatus f ≤ 3 := by
  cases f <;> simp only [forceStatus] <;> decide

theorem actWords_zero : actWords 0 0 = true := rfl

theorem code_ne_two (e : Evidence) : (e.code != 2) = (e != .no) := by cases e <;> rfl

theorem forceStatus_never (f : Force) : (forceStatus f != 1) = (f != .never) := by
  cases f <;> rfl

theorem forceWords (f : Force) : (forceStatus f == 2 || forceTime f == 0) = true := by
  cases f <;> rfl

/-- The known word of a chain's final state: 0 for no period, 1 when the last review counted, 2
when it did not. -/
def knownOf (key : UInt64) (rs : List Review) : UInt64 :=
  match rs.getLast? with
  | none => 0
  | some rl => if (rl.due.counted (rl.quality key)).isSome then 1 else 2

theorem run_known (key : UInt64) (rs : List Review) (now : UInt64) :
    (Chain.initial.run key rs now).next.words.2 = knownOf key rs := by
  have gen : ∀ (c : Chain) (rs : List Review), rs ≠ [] →
      (rs.foldl (fun c r => c.step key r now) c).next.words.2 = knownOf key rs := by
    intro c rs h
    induction rs generalizing c with
    | nil => exact absurd rfl h
    | cons r rs ih =>
      simp only [List.foldl_cons]
      cases rs with
      | nil =>
        simp only [List.foldl_nil, Chain.step, knownOf, List.getLast?_singleton]
        cases r.due.counted (r.quality key) <;> rfl
      | cons r' rs' =>
        rw [ih _ (by simp)]
        simp [knownOf, List.getLast?_cons_cons]
  cases rs with
  | nil => rfl
  | cons r rs => exact gen _ _ (by simp)

theorem knownOf_le (key : UInt64) (rs : List Review) : knownOf key rs ≤ 2 := by
  unfold knownOf
  split
  · decide
  · split <;> decide

/-! The plan links. -/

theorem planFound_eq (e : Episode) (o : Occurrence) :
    planFound e o = Search.of ((e.plans.find? (·.key == o.key)).map
      fun p => (p.assessed.status, p.assessed.time, 0)) :=
  seek_fold e.plans o.key (·.key) (·.assessed.status) (·.assessed.time) (fun _ => 0)

/-- On occurrences whose recorded times are at most `now`, the plan link word is the plan links'
summary. -/
theorem planLinkWord_eq (e : Episode) (now : UInt64)
    (ho : ∀ o ∈ e.occurrences, o.Canonical now) : planLinkWord e now = e.planLinks.bits := by
  have fwd : e.occurrences.map (planLinkOf e now) = (e.occurrences.map fun o =>
      if o.facts.required = .no then Summary.empty
      else
        match e.plans.find? (·.key == o.key) with
        | none => Summary.unknownOnly
        | some p =>
          if p.assessed = o.assessment.submission.act then Summary.empty
          else Summary.inconsistentOnly).map Summary.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro o m
    obtain ⟨hlt, hmod⟩ := triggers_lt o.facts
    have hc := occurrence_row o now (ho o m)
    simp only [Function.comp, planLinkOf, planFound_eq, hc, Occurrence.results]
    have hs := actWords_act o.assessment.submission.act
    cases hf : e.plans.find? (·.key == o.key) with
    | none =>
      by_cases hr : o.facts.required = .no
      · simp [planLink, actWords_zero, hlt, hmod, hr, hs, Search.of, Evidence.code, empty_bits]
      · have hr' : (o.facts.required.code == 2) = false := by rw [code_two]; simpa using hr
        simp [planLink, actWords_zero, hlt, hmod, hr, hr', hs, Search.of, unknownOnly_bits]
    | some p =>
      have ha := actWords_act p.assessed
      by_cases hr : o.facts.required = .no
      · simp [planLink, hlt, hmod, hr, hs, ha, Search.of, Evidence.code, empty_bits]
      · have hr' : (o.facts.required.code == 2) = false := by rw [code_two]; simpa using hr
        by_cases he : p.assessed = o.assessment.submission.act
        · simp [planLink, hlt, hmod, hr, hr', hs, he, Search.of, empty_bits]
        · have he' : (p.assessed.status == o.assessment.submission.act.status &&
              p.assessed.time == o.assessment.submission.act.time) = false := by
            cases h : (p.assessed.status == o.assessment.submission.act.status &&
              p.assessed.time == o.assessment.submission.act.time)
            · rfl
            · exact absurd ((act_words_eq _ _).mp h) he
          simp [planLink, hlt, hmod, hr, hr', hs, ha, he, he', Search.of, inconsistentOnly_bits]
  have rev : e.plans.map (planClaimOf e now) = (e.plans.map fun p =>
      if e.occurrences.any (fun o => o.key == p.key && o.facts.required != .no) then
        Summary.empty
      else Summary.inconsistentOnly).map Summary.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, planClaimOf]
    rw [claim_fold e.occurrences (fun o => o.key == p.key && o.facts.required != .no)]
    · split <;> rfl
    · intro o m
      rw [occurrence_row o now (ho o m)]
      simp [claimPlan, Occurrence.results, (triggers_lt o.facts).1]
    · intro o m
      rw [occurrence_row o now (ho o m)]
      obtain ⟨hlt, hmod⟩ := triggers_lt o.facts
      simp [claimPlan, Occurrence.results, hlt, hmod, code_ne_two]
  unfold planLinkWord
  rw [fwd, rev, ← List.map_append, uniteAll_union, union_append]
  rfl

/-! The event links. -/

theorem eventFound_eq (e : Episode) (o : Occurrence) :
    eventFound e o = Search.of ((e.events.find? (·.key == o.key)).map
      fun r => (r.facts.word, r.review.start, r.inForce.code)) :=
  seek_fold e.events o.key (·.key) (·.facts.word) (·.review.start) (·.inForce.code)

/-- On plan rows whose recorded times are at most `now`, the event link word is the event links'
summary. -/
theorem eventLinkWord_eq (e : Episode) (now : UInt64) (hp : ∀ p ∈ e.plans, p.Canonical now) :
    eventLinkWord e now = (e.eventLinks now).bits := by
  have fwd : e.occurrences.map (eventLinkOf e now) = (e.occurrences.map fun o =>
      match e.events.find? (·.key == o.key) with
      | none => Summary.unknownOnly
      | some r =>
        if r.facts = o.facts ∧ r.review.start = o.time ∧ o.time ≤ now then
          r.inForce.agrees (e.inForceAt o.time)
        else Summary.inconsistentOnly).map Summary.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro o _
    simp only [Function.comp, eventLinkOf, eventFound_eq, plansAt_code e now o.time hp]
    have hf := facts_lt o.facts
    have hi := evidence_le (e.inForceAt o.time)
    cases e.events.find? (·.key == o.key) with
    | none => simp [eventLink, Search.of, hf, hi, unknownOnly_bits]
    | some r =>
      have hrf := facts_lt r.facts
      have hrc := evidence_le r.inForce
      have hw := facts_word_eq r.facts o.facts
      by_cases hc : r.facts = o.facts ∧ r.review.start = o.time ∧ o.time ≤ now
      · obtain ⟨h1, h2, h3⟩ := hc
        simp [eventLink, Search.of, hf, hi, hrc, h1, h2, h3, agrees_code]
      · have hb : (r.facts.word == o.facts.word && r.review.start == o.time &&
            decide (o.time ≤ now)) = false := by
          cases h : (r.facts.word == o.facts.word && r.review.start == o.time &&
              decide (o.time ≤ now))
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact absurd ⟨by rw [← factsOf_facts r.facts, h.1.1, factsOf_facts], h.1.2, h.2⟩ hc
        simp only [eventLink, Search.of, Option.map_some]
        simp [hf, hi, hrf, hrc, hb, hc, inconsistentOnly_bits]
  have rev : e.events.map (eventClaimOf e) = (e.events.map fun r =>
      if e.occurrences.any (·.key == r.key) then Summary.empty
      else Summary.inconsistentOnly).map Summary.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, eventClaimOf]
    rw [claim_fold e.occurrences (·.key == r.key)]
    · split <;> rfl
    · intro o _
      simp [claimEvent]
    · intro o _
      by_cases hk : o.key = r.key <;> simp [claimEvent, hk]
  unfold eventLinkWord
  rw [fwd, rev, ← List.map_append, uniteAll_union, union_append]
  rfl

/-! The chain links. -/

theorem chainFound_eq (e : Episode) (now : UInt64) (p : Plan) :
    chainFound e now p = Search.of ((e.periodic.find? (·.1 == p.key)).map
      fun kr => (firstStart kr.2, (Cases.chainWords kr.1 kr.2 now).2.1, 0)) :=
  seek_fold e.periodic p.key (·.1) (fun kr => firstStart kr.2)
    (fun kr => (Cases.chainWords kr.1 kr.2 now).2.1) (fun _ => 0)

/-- On canonical plan rows and reviews (recorded times at most `now`, and each review in its
period: its start at most its deadline and its completion at or after its start), the chain link
word is the chain links' summary. -/
theorem chainLinkWord_eq (e : Episode) (now : UInt64) (hp : ∀ p ∈ e.plans, p.Canonical now)
    (hc : ∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now) :
    chainLinkWord e now = e.chainLinks.bits := by
  have fwd : e.plans.map (chainLinkOf e now) = (e.plans.map fun p =>
      match p.force with
      | .since i =>
        match e.periodic.find? (·.1 == p.key) with
        | none => Summary.unknownOnly
        | some (_, rs) =>
          match rs.head?, rs.getLast? with
          | some r0, some rl =>
            if r0.start ≠ i then Summary.inconsistentOnly
            else if (rl.due.counted (rl.quality p.key)).isSome then Summary.unknownOnly
            else Summary.empty
          | _, _ => Summary.unknownOnly
      | .never => Summary.empty
      | .unknown => Summary.unknownOnly
      | .inconsistent => Summary.inconsistentOnly).map Summary.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p m
    simp only [Function.comp, chainLinkOf, forceOf_plan p now (hp p m), chainFound_eq]
    cases hf : e.periodic.find? (·.1 == p.key) with
    | none =>
      cases p.force <;> simp [chainLink, Search.of, forceStatus, forceTime, unknownOnly_bits,
        inconsistentOnly_bits, empty_bits]
    | some kr =>
      obtain ⟨key, rs⟩ := kr
      have hk : key = p.key := by simpa using List.find?_some hf
      have mem := List.mem_of_find?_eq_some hf
      subst hk
      have cw := Cases.chain_words p.key rs now (hc _ mem)
      simp only [Option.map_some, Search.of, cw, Chain.words, run_known]
      have kl := knownOf_le p.key rs
      cases p.force with
      | since i =>
        cases rs with
        | nil => simp [chainLink, forceStatus, forceTime, knownOf, unknownOnly_bits]
        | cons r0 rs' =>
          simp only [List.head?_cons, firstStart, Option.map_some, Option.getD_some]
          unfold knownOf
          cases hl : (r0 :: rs').getLast? with
          | none => simp [chainLink, forceStatus, forceTime, unknownOnly_bits]
          | some rl =>
            by_cases hs : r0.start = i
            · cases hct : rl.due.counted (rl.quality p.key) <;>
                simp [chainLink, forceStatus, forceTime, hs, hct, unknownOnly_bits, empty_bits]
            · simp only [chainLink, forceStatus, forceTime]
              split <;> simp [hs, inconsistentOnly_bits]
      | never => simp [chainLink, forceStatus, forceTime, kl, empty_bits]
      | unknown => simp [chainLink, forceStatus, forceTime, kl, unknownOnly_bits]
      | inconsistent => simp [chainLink, forceStatus, forceTime, kl, inconsistentOnly_bits]
  have rev : e.periodic.map (chainClaimOf e now) = (e.periodic.map fun kr =>
      if e.plans.any fun p => p.key == kr.1 && p.force != .never then Summary.empty
      else Summary.inconsistentOnly).map Summary.bits := by
    rw [List.map_map]
    apply List.map_congr_left
    intro kr _
    simp only [Function.comp, chainClaimOf]
    rw [claim_fold e.plans (fun p => p.key == kr.1 && p.force != .never)]
    · split <;> rfl
    · intro p m
      simp [claimChain, forceOf_plan p now (hp p m), forceStatus_le]
    · intro p m
      have := forceStatus_never p.force
      simp only [claimChain, forceOf_plan p now (hp p m), forceStatus_le]
      by_cases hk : p.key = kr.1 <;> by_cases hn : p.force = .never <;> simp_all
  unfold chainLinkWord
  rw [fwd, rev, ← List.map_append, uniteAll_union, union_append]
  rfl

/-! The host procedure. -/

/-- The host procedure computes the episode's summary for every episode of canonical rows, with
every link from the calls of `Demos/ATC/Habitat.lean` and every row from the calls of
`Demos/ATC/Wildlife.lean`, for lists of any length. -/
theorem host_summary (e : Episode) (now : UInt64)
    (ho : ∀ o ∈ e.occurrences, o.Canonical now) (hp : ∀ p ∈ e.plans, p.Canonical now)
    (hc : ∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now)
    (he : ∀ r ∈ e.events, r.review.Canonical now) :
    host e now = (e.summary now).map Cases.Kinds.bits := by
  rw [← Cases.host_summary e now ho hp hc he]
  unfold host Cases.host
  rw [planLinkWord_eq e now ho, eventLinkWord_eq e now hp, chainLinkWord_eq e now hp hc]
  simp only [Cases.bits_ne, or_bits, Bool.or_false]

/-! Malformed words.  Each call returns its malformed value exactly when its words are not
well-formed. -/

theorem actWords_iff (s t : UInt64) :
    actWords s t = true ↔ ∃ a : Act, a.status = s ∧ a.time = t := by
  constructor
  · intro h
    simp only [actWords, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases h0 : s = 0
    · subst h0
      exact ⟨.unknown, rfl, (h2.resolve_left (by decide)).symm⟩
    by_cases h1' : s = 1
    · subst h1'
      exact ⟨.outstanding, rfl, (h2.resolve_left (by decide)).symm⟩
    by_cases h2' : s = 2
    · subst h2'
      exact ⟨.done t, rfl, rfl⟩
    have h3 : s = 3 := by
      have := UInt64.le_iff_toNat_le.mp h1
      have a0 : s.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have a1 : s.toNat ≠ 1 := fun e => h1' (UInt64.toNat_inj.mp e)
      have a2 : s.toNat ≠ 2 := fun e => h2' (UInt64.toNat_inj.mp e)
      apply UInt64.toNat_inj.mp
      simp only [UInt64.reduceToNat] at this ⊢
      omega
    subst h3
    exact ⟨.inconsistent, rfl, (h2.resolve_left (by decide)).symm⟩
  · rintro ⟨a, rfl, rfl⟩
    exact actWords_act a

theorem force_malformed (det istatus itime : UInt64) :
    (force det istatus itime).1 = 4 ↔ (det ≤ 4 && actWords istatus itime) = false := by
  unfold force
  split
  · rename_i h
    simp only [h, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals simp
  · rename_i h
    simpa using h

theorem forceAt_malformed (acc fstatus ftime t : UInt64) :
    forceAt acc fstatus ftime t = 4 ↔
      (acc ≤ 3 && fstatus ≤ 3 && (fstatus == 2 || ftime == 0)) = false := by
  unfold forceAt either atTime
  split
  · rename_i h
    simp only [h, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals simp
  · rename_i h
    simpa using h

theorem seek_malformed (found a b c key k x y z : UInt64) :
    (seek found a b c key k x y z).1 = 2 ↔ found ≠ 0 ∧ found ≠ 1 := by
  unfold seek
  by_cases h0 : found = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    split <;> simp
  · by_cases h1 : found = 1
    · subst h1
      simp
    · simp [h0, h1]

theorem planLink_malformed (trig sstatus stime found astatus atime : UInt64) :
    planLink trig sstatus stime found astatus atime = 32 ↔
      (trig < 4096 && actWords sstatus stime && found ≤ 1 && actWords astatus atime) = false := by
  unfold planLink
  split
  · rename_i h
    simp only [h, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals simp
  · rename_i h
    simpa using h

theorem claimPlan_malformed (state pkey okey trig : UInt64) :
    claimPlan state pkey okey trig = 32 ↔
      ((state == 0 || state == 16) && trig < 4096) = false := by
  unfold claimPlan
  by_cases ht : trig < 4096
  · by_cases h0 : state = 0
    · subst h0
      simp [ht]
    · by_cases h16 : state = 16
      · subst h16
        simp [ht] <;> split <;> simp
      · simp [h0, h16]
  · simp [ht]

theorem eventLink_malformed (found ofacts otime now rfacts rstart rforce plans : UInt64) :
    eventLink found ofacts otime now rfacts rstart rforce plans = 32 ↔
      (found ≤ 1 && ofacts < 262144 && rfacts < 262144 && rforce ≤ 3 && plans ≤ 3) = false := by
  unfold eventLink agrees
  split
  · rename_i h
    simp only [h, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals simp
  · rename_i h
    simpa using h

theorem claimEvent_malformed (state rkey okey : UInt64) :
    claimEvent state rkey okey = 32 ↔ (state == 0 || state == 16) = false := by
  unfold claimEvent
  by_cases h0 : state = 0
  · subst h0
    simp
  · by_cases h16 : state = 16
    · subst h16
      simp <;> split <;> simp
    · simp [h0, h16]

theorem chainLink_malformed (fstatus ftime found first known : UInt64) :
    chainLink fstatus ftime found first known = 32 ↔
      (fstatus ≤ 3 && (fstatus == 2 || ftime == 0) && found ≤ 1 && known ≤ 2) = false := by
  unfold chainLink
  split
  · rename_i h
    simp only [h, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals simp
  · rename_i h
    simpa using h

theorem claimChain_malformed (state ckey pkey fstatus : UInt64) :
    claimChain state ckey pkey fstatus = 32 ↔
      ((state == 0 || state == 16) && fstatus ≤ 3) = false := by
  unfold claimChain
  by_cases ht : fstatus ≤ 3
  · by_cases h0 : state = 0
    · subst h0
      simp [ht]
    · by_cases h16 : state = 16
      · subst h16
        simp [ht] <;> split <;> simp
      · simp [h0, h16]
  · simp [ht]

theorem unite_malformed (acc s : UInt64) : unite acc s = 32 ↔ (acc < 32 && s < 32) = false := by
  unfold unite
  split
  · rename_i h
    simp only [h, Bool.true_eq_false, iff_false]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro e
    have : (acc ||| s).toNat < 32 := by
      rw [UInt64.toNat_or]
      exact Nat.or_lt_two_pow (n := 5) (UInt64.lt_iff_toNat_lt.mp h.1)
        (UInt64.lt_iff_toNat_lt.mp h.2)
    rw [e] at this
    exact absurd this (by decide)
  · rename_i h
    simpa using h

/-! Rows that are not canonical.  A row with a recorded time after `now`, or a review outside its
period, has words that no canonical row has, so its old call returns a summary of 32, its fold
returns 32, and the host returns no summary; the link calls play no part in it. -/

theorem act_of_words {a b : Act} (h1 : a.status = b.status) (h2 : a.time = b.time) : a = b :=
  (act_words_eq a b).mp (by simp [h1, h2])

theorem decision_of_words {a b : Decision} (h1 : a.status = b.status) (h2 : a.time = b.time) :
    a = b := by
  cases a <;> cases b <;> simp_all [Decision.status, Decision.time]

/-- A fold of `combine` that meets a summary of 32 ends with the summary 32. -/
theorem fold_refused (rows : List (UInt64 × UInt64)) (h : ∃ r ∈ rows, r.2 = 32) :
    (Cases.foldRows rows).2.2 = 32 := by
  have stay : ∀ rows : List (UInt64 × UInt64),
      rows.foldl (fun s r => combine s.1 s.2.1 s.2.2 r.1 r.2) (0, 0, 32) = (0, 0, 32) := by
    intro rows
    induction rows with
    | nil => rfl
    | cons r rows ih => simp only [List.foldl_cons, Cases.combine_refused]; exact ih
  have gen : ∀ (rows : List (UInt64 × UInt64)) (s : UInt64 × UInt64 × UInt64),
      (∃ r ∈ rows, r.2 = 32) →
        rows.foldl (fun s r => combine s.1 s.2.1 s.2.2 r.1 r.2) s = (0, 0, 32) := by
    intro rows
    induction rows with
    | nil => intro s ⟨_, m, _⟩; cases m
    | cons r rows ih =>
      intro s ⟨x, m, hx⟩
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp m with rfl | m
      · have : combine s.1 s.2.1 s.2.2 x.1 x.2 = (0, 0, 32) := by simp [combine, hx]
        rw [this]
        exact stay rows
      · exact ih _ ⟨x, m, hx⟩
  unfold Cases.foldRows
  rw [gen rows (0, 0, 0) h]

theorem occurrence_rejected (o : Occurrence) (now : UInt64) (h : ¬ o.Canonical now) :
    (o.call now).2.2.2.2.2.1 = 32 ∧ (o.call now).2.2.2.2.2.2 = 32 := by
  unfold Occurrence.call
  rw [occurrence_malformed]
  · exact ⟨rfl, rfl⟩
  · rintro ⟨o', c, w⟩
    simp only [Occurrence.words, List.cons.injEq, and_true] at w
    obtain ⟨-, -, -, a1, a2, -, -, -, -, b1, b2, -, c1, c2⟩ := w
    apply h
    obtain ⟨x, y, z⟩ := c
    rw [act_of_words a1 a2] at x
    rw [act_of_words b1 b2] at y
    rw [act_of_words c1 c2] at z
    exact ⟨x, y, z⟩

theorem plan_rejected (p : Plan) (now : UInt64) (h : ¬ p.Canonical now) :
    (p.call now).2.2.2.2.2.2 = 32 := by
  unfold Plan.call
  rw [plan_malformed]
  · rintro ⟨p', c, w⟩
    simp only [Plan.words, List.cons.injEq, and_true] at w
    obtain ⟨-, d1, d2, -, a1, a2, -, -, -, s1, s2, p1, p2, -, i1, i2, -, m1, m2⟩ := w
    apply h
    obtain ⟨u, v, x, y, z, q⟩ := c
    rw [decision_of_words d1 d2] at u
    rw [act_of_words a1 a2] at v
    rw [act_of_words s1 s2] at x
    rw [act_of_words p1 p2] at y
    rw [act_of_words i1 i2] at z
    rw [act_of_words m1 m2] at q
    exact ⟨u, v, x, y, z, q⟩

theorem review_canonical {r r' : Review} (w : r'.words = r.words) (now : UInt64) :
    r'.Canonical now → r.Canonical now := by
  simp only [Review.words, List.cons.injEq, and_true] at w
  obtain ⟨-, -, st, dl, a1, a2⟩ := w
  intro c
  unfold Review.Canonical at c ⊢
  rw [st, dl, act_of_words a1 a2] at c
  exact c

theorem event_rejected (r : EventReview) (now : UInt64) (h : ¬ r.review.Canonical now) :
    (r.call now).2.2.2 = 32 := by
  unfold EventReview.call
  rw [event_malformed]
  · rintro ⟨r', c, w⟩
    simp only [EventReview.words, List.cons.injEq, and_true] at w
    obtain ⟨-, -, -, c1, c2, c3, c4, c5, c6⟩ := w
    exact h (review_canonical (r := r.review) (r' := r'.review)
      (by simp [Review.words, c1, c2, c3, c4, c5, c6]) now c)

theorem periodic_refused (e k key cites coverage start deadline status time now : UInt64) :
    periodic e k 32 key cites coverage start deadline status time now = (0, 0, 32, 7, 0) := by
  apply periodic_malformed
  rintro ⟨r, c, -, hc, -⟩
  have hb := bits_lt c.seen
  have : c.seen.bits = 32 := congrArg (·.2.2) hc
  rw [this] at hb
  exact absurd hb (by decide)

theorem chain_rejected (key : UInt64) (rs : List Review) (now : UInt64)
    (h : ∃ r ∈ rs, ¬ r.Canonical now) : (Cases.chainWords key rs now).2.2 = 32 := by
  have stay : ∀ rs : List Review, rs.foldl (fun s r =>
      let x := periodic s.1 s.2.1 s.2.2 key r.cites r.word r.start r.due.deadline
        r.due.act.status r.due.act.time now
      (x.1, x.2.1, x.2.2.1)) (0, 0, 32) = (0, 0, 32) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.foldl_cons, periodic_refused]; exact ih
  have gen : ∀ (rs : List Review) (s : UInt64 × UInt64 × UInt64),
      (∃ r ∈ rs, ¬ r.Canonical now) → rs.foldl (fun s r =>
        let x := periodic s.1 s.2.1 s.2.2 key r.cites r.word r.start r.due.deadline
          r.due.act.status r.due.act.time now
        (x.1, x.2.1, x.2.2.1)) s = (0, 0, 32) := by
    intro rs
    induction rs with
    | nil => intro s ⟨_, m, _⟩; cases m
    | cons r rs ih =>
      intro s ⟨x, m, hx⟩
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp m with rfl | m
      · rw [periodic_malformed]
        · exact stay rs
        · rintro ⟨r', c, rc, -, w⟩
          exact hx (review_canonical w now rc)
      · exact ih _ ⟨x, m, hx⟩
  unfold Cases.chainWords
  rw [gen rs (0, 0, 0) h]

/-- The host returns no summary for an episode with a row that is not canonical: a recorded time
after `now`, or a review outside its period. -/
theorem host_rejects (e : Episode) (now : UInt64)
    (h : ¬ ((∀ o ∈ e.occurrences, o.Canonical now) ∧ (∀ p ∈ e.plans, p.Canonical now) ∧
      (∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now) ∧
      (∀ r ∈ e.events, r.review.Canonical now))) : host e now = none := by
  unfold host
  extract_lets a b c d f pl el cl
  suffices hor : (a == 32 || b == 32 || c == 32 || d == 32 || f == 32) = true by
    have hall : (a == 32 || b == 32 || c == 32 || d == 32 || f == 32 || pl == 32 || el == 32 ||
        cl == 32) = true := by
      simp only [hor, Bool.true_or]
    simp only [hall, ↓reduceIte]
  by_cases ho : ∀ o ∈ e.occurrences, o.Canonical now
  · by_cases hp : ∀ p ∈ e.plans, p.Canonical now
    · by_cases hc : ∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now
      · by_cases he : ∀ r ∈ e.events, r.review.Canonical now
        · exact absurd ⟨ho, hp, hc, he⟩ h
        · obtain ⟨r, m, hr⟩ : ∃ r ∈ e.events, ¬ r.review.Canonical now := by
            simpa using he
          have hf : f = 32 := fold_refused (e.events.map fun r => (r.key, (r.call now).2.2.2))
            ⟨(r.key, (r.call now).2.2.2), List.mem_map.mpr ⟨r, m, rfl⟩,
              by simpa using event_rejected r now hr⟩
          simp [hf]
      · obtain ⟨kr, m, r, mr, hr⟩ : ∃ kr ∈ e.periodic, ∃ r ∈ kr.2, ¬ r.Canonical now := by
          simpa using hc
        have hd : d = 32 := fold_refused
          (e.periodic.map fun kr => (kr.1, (Cases.chainWords kr.1 kr.2 now).2.2))
          ⟨(kr.1, (Cases.chainWords kr.1 kr.2 now).2.2), List.mem_map.mpr ⟨kr, m, rfl⟩,
            by simpa using chain_rejected kr.1 kr.2 now ⟨r, mr, hr⟩⟩
        simp [hd]
    · obtain ⟨p, m, hp'⟩ : ∃ p ∈ e.plans, ¬ p.Canonical now := by simpa using hp
      have hc : c = 32 := fold_refused (e.plans.map fun p => (p.key, (p.call now).2.2.2.2.2.2))
        ⟨(p.key, (p.call now).2.2.2.2.2.2), List.mem_map.mpr ⟨p, m, rfl⟩,
          by simpa using plan_rejected p now hp'⟩
      simp [hc]
  · obtain ⟨o, m, ho'⟩ : ∃ o ∈ e.occurrences, ¬ o.Canonical now := by simpa using ho
    have ha : a = 32 := fold_refused
      (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.1))
      ⟨(o.key, (o.call now).2.2.2.2.2.1), List.mem_map.mpr ⟨o, m, rfl⟩,
        by simpa using (occurrence_rejected o now ho').1⟩
    simp [ha]

end Demos.ATC.Habitat
