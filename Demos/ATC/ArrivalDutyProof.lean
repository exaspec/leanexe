module

public import Demos.ATC.ArrivalDuty
public import Demos.ATC.ArrivalDutyWords

@[expose] public section

/-! The arrival duty words against the specification on arbitrary words.  Each word judge equals
`Judged` of its rule by a kernel table over the four values of each fact (`comm_word`,
`radar_word`, `interval_word`, `duty_word`, `assist_word`, `all2`, `all3`, `all4`), and each export's
theorem decodes its words and rewrites to the tables: an export returns 0 exactly when some word is
malformed, and otherwise the codes of the specification's judgments of the decoded facts. -/

namespace Demos.ATC.ArrivalDuty

open Demos.ATC (WakeClass)
open Demos.ATC.ArrivalDuty.Words

/-! ## Encodings -/

def Fact.word : Fact → UInt64
  | .unknown => 0 | .yes => 1 | .no => 2 | .conflict => 3

def Fact.ofWord (w : UInt64) : Fact :=
  if w = 1 then .yes else if w = 2 then .no else if w = 3 then .conflict else .unknown

def wakeWord : WakeClass → UInt64
  | .A => 1 | .B => 2 | .C => 3 | .D => 4 | .E => 5 | .F => 6 | .G => 7 | .H => 8 | .I => 9

def wakeOf (w : UInt64) : WakeClass :=
  if w = 2 then .B else if w = 3 then .C else if w = 4 then .D else if w = 5 then .E
  else if w = 6 then .F else if w = 7 then .G else if w = 8 then .H else if w = 9 then .I else .A

def Judgment.ofCode (w : UInt64) : Judgment :=
  if w = 1 then .met else if w = 2 then .failed else if w = 3 then .pending
  else if w = 4 then .unknown else if w = 5 then .inconsistent else .notApplicable

def Relation.ofWord (w : UInt64) : Relation :=
  if w = 1 then .same else if w = 2 then .parallel else if w = 3 then .other else .unknown

def Kind.ofWord (w : UInt64) : Kind :=
  if w = 1 then .land else if w = 2 then .touchAndGo else if w = 3 then .stopAndGo
  else if w = 4 then .lowApproach else if w = 5 then .option else if w = 6 then .continue
  else if w = 7 then .other else .unknown

def facts4 : List Fact := [.yes, .no, .unknown, .conflict]

theorem mem_facts4 (a : Fact) : a ∈ facts4 := by cases a <;> simp [facts4]

def judgments : List Judgment := [.met, .failed, .pending, .unknown, .inconsistent, .notApplicable]

theorem mem_judgments (j : Judgment) : j ∈ judgments := by cases j <;> simp [judgments]

theorem code_inj {j k : Judgment} : j.code = k.code ↔ j = k := by
  cases j <;> cases k <;> decide

theorem word_of_le {w : UInt64} (h : w ≤ 3) : ∃ f : Fact, w = f.word ∧ Fact.ofWord w = f := by
  have := UInt64.le_iff_toNat_le.mp h
  have e : w = (w.toNat).toUInt64 := by simp
  simp at this
  rcases (show w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 by omega) with
    h | h | h | h <;> rw [h] at e <;> subst e
  · exact ⟨.unknown, rfl, rfl⟩
  · exact ⟨.yes, rfl, rfl⟩
  · exact ⟨.no, rfl, rfl⟩
  · exact ⟨.conflict, rfl, rfl⟩

theorem cat_of_ok {w : UInt64} (h : catOk w = true) : ∃ c : WakeClass, w = wakeWord c ∧ wakeOf w = c := by
  simp only [catOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := UInt64.le_iff_toNat_le.mp h.1
  have h2 := UInt64.le_iff_toNat_le.mp h.2
  have e : w = (w.toNat).toUInt64 := by simp
  simp at h1 h2
  rcases (show w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4 ∨ w.toNat = 5 ∨ w.toNat = 6 ∨
      w.toNat = 7 ∨ w.toNat = 8 ∨ w.toNat = 9 by omega) with
    h | h | h | h | h | h | h | h | h <;> rw [h] at e <;> subst e
  · exact ⟨.A, rfl, rfl⟩
  · exact ⟨.B, rfl, rfl⟩
  · exact ⟨.C, rfl, rfl⟩
  · exact ⟨.D, rfl, rfl⟩
  · exact ⟨.E, rfl, rfl⟩
  · exact ⟨.F, rfl, rfl⟩
  · exact ⟨.G, rfl, rfl⟩
  · exact ⟨.H, rfl, rfl⟩
  · exact ⟨.I, rfl, rfl⟩

/-! ## Kernel tables of the word judges -/

theorem fand_table : ∀ a ∈ facts4, ∀ b ∈ facts4, fand a.word b.word = (a.and b).word := by
  decide +kernel

theorem fand_word (a b : Fact) : fand a.word b.word = (a.and b).word :=
  fand_table a (mem_facts4 a) b (mem_facts4 b)

theorem forW_table : ∀ a ∈ facts4, ∀ b ∈ facts4, forW a.word b.word = (a.or b).word := by
  decide +kernel

theorem forW_word (a b : Fact) : forW a.word b.word = (a.or b).word :=
  forW_table a (mem_facts4 a) b (mem_facts4 b)

theorem comm_table : ∀ r ∈ facts4, ∀ d ∈ facts4, ∀ c ∈ facts4, ∀ l ∈ facts4, ∀ j ∈ judgments,
    (comm r.word d.word c.word l.word = j.code ↔ Judged communication [r, d, c, l] j) := by
  decide +kernel

theorem comm_word (r d c l : Fact) (j : Judgment) :
    comm r.word d.word c.word l.word = j.code ↔ Judged communication [r, d, c, l] j :=
  comm_table r (mem_facts4 r) d (mem_facts4 d) c (mem_facts4 c) l (mem_facts4 l) j
    (mem_judgments j)

theorem comm_codes : ∀ r ∈ facts4, ∀ d ∈ facts4, ∀ c ∈ facts4, ∀ l ∈ facts4,
    ∃ j ∈ judgments, comm r.word d.word c.word l.word = j.code := by
  decide +kernel

theorem radar_table : ∀ a ∈ facts4, ∀ r ∈ facts4, ∀ l ∈ facts4, ∀ j ∈ judgments,
    (radarW a.word r.word l.word = j.code ↔ Judged radarRule [a, r, l] j) := by
  decide +kernel

theorem radar_word (a r l : Fact) (j : Judgment) :
    radarW a.word r.word l.word = j.code ↔ Judged radarRule [a, r, l] j :=
  radar_table a (mem_facts4 a) r (mem_facts4 r) l (mem_facts4 l) j (mem_judgments j)

theorem interval_table : ∀ a ∈ facts4, ∀ iv ∈ judgments, ∀ j ∈ judgments,
    (intervalW a.word iv.code = j.code ↔ Judged (intervalRule iv) [a] j) := by
  decide +kernel

theorem interval_word (a : Fact) (iv j : Judgment) :
    intervalW a.word iv.code = j.code ↔ Judged (intervalRule iv) [a] j :=
  interval_table a (mem_facts4 a) iv (mem_judgments iv) j (mem_judgments j)

theorem duty_table : ∀ a ∈ facts4, ∀ r ∈ facts4, ∀ l ∈ facts4, ∀ iv ∈ judgments,
    ∀ j ∈ judgments,
    (dutyW a.word r.word l.word iv.code = j.code ↔ Judged (separationRule iv) [a, r, l] j) := by
  decide +kernel

theorem duty_word (a r l : Fact) (iv j : Judgment) :
    dutyW a.word r.word l.word iv.code = j.code ↔ Judged (separationRule iv) [a, r, l] j :=
  duty_table a (mem_facts4 a) r (mem_facts4 r) l (mem_facts4 l) iv (mem_judgments iv) j
    (mem_judgments j)

theorem assist_table : ∀ w ∈ facts4, ∀ e ∈ facts4, ∀ p ∈ facts4, ∀ l ∈ facts4, ∀ j ∈ judgments,
    (assistW w.word e.word p.word l.word = j.code ↔ Judged assistRule [w, e, p, l] j) := by
  decide +kernel

theorem assist_word (w e p l : Fact) (j : Judgment) :
    assistW w.word e.word p.word l.word = j.code ↔ Judged assistRule [w, e, p, l] j :=
  assist_table w (mem_facts4 w) e (mem_facts4 e) p (mem_facts4 p) l (mem_facts4 l) j
    (mem_judgments j)

theorem all2_table : ∀ a ∈ facts4, ∀ b ∈ facts4, ∀ j ∈ judgments,
    (appCode (fand a.word b.word) = j.code ↔ Judged allTrue [a, b] j) := by
  decide +kernel

theorem all3_table : ∀ a ∈ facts4, ∀ b ∈ facts4, ∀ c ∈ facts4, ∀ j ∈ judgments,
    (appCode (fand a.word (fand b.word c.word)) = j.code ↔ Judged allTrue [a, b, c] j) := by
  decide +kernel

theorem all4_table : ∀ a ∈ facts4, ∀ b ∈ facts4, ∀ c ∈ facts4, ∀ d ∈ facts4, ∀ j ∈ judgments,
    (appCode (fand a.word (fand b.word (fand c.word d.word))) = j.code ↔
      Judged allTrue [a, b, c, d] j) := by
  decide +kernel

theorem all2 (a b : Fact) (j : Judgment) :
    appCode (fand a.word b.word) = j.code ↔ Judged allTrue [a, b] j :=
  all2_table a (mem_facts4 a) b (mem_facts4 b) j (mem_judgments j)

theorem all3 (a b c : Fact) (j : Judgment) :
    appCode (fand a.word (fand b.word c.word)) = j.code ↔ Judged allTrue [a, b, c] j :=
  all3_table a (mem_facts4 a) b (mem_facts4 b) c (mem_facts4 c) j (mem_judgments j)

theorem all4 (a b c d : Fact) (j : Judgment) :
    appCode (fand a.word (fand b.word (fand c.word d.word))) = j.code ↔
      Judged allTrue [a, b, c, d] j :=
  all4_table a (mem_facts4 a) b (mem_facts4 b) c (mem_facts4 c) d (mem_facts4 d) j
    (mem_judgments j)

def wakes : List WakeClass := [.A, .B, .C, .D, .E, .F, .G, .H, .I]

theorem mem_wakes (c : WakeClass) : c ∈ wakes := by cases c <;> simp [wakes]

theorem pair_table : ∀ f ∈ wakes, ∀ l ∈ wakes,
    listedW (wakeWord f) (wakeWord l) = decide (Listed f l) ∧
      crossingLeaderW (wakeWord l) = decide (CrossingLeader l) ∧
      vfrPairW (wakeWord f) (wakeWord l) = decide (VfrPair f l) ∧
      ((Required f l = none ∧ requiredW (wakeWord f) (wakeWord l) = 0) ∨
        (Required f l = some 180 ∧ requiredW (wakeWord f) (wakeWord l) = 180) ∨
        (Required f l = some 120 ∧ requiredW (wakeWord f) (wakeWord l) = 120)) := by
  decide +kernel

theorem pair_words (f l : WakeClass) :
    listedW (wakeWord f) (wakeWord l) = decide (Listed f l) ∧
      crossingLeaderW (wakeWord l) = decide (CrossingLeader l) ∧
      vfrPairW (wakeWord f) (wakeWord l) = decide (VfrPair f l) ∧
      ((Required f l = none ∧ requiredW (wakeWord f) (wakeWord l) = 0) ∨
        (Required f l = some 180 ∧ requiredW (wakeWord f) (wakeWord l) = 180) ∨
        (Required f l = some 120 ∧ requiredW (wakeWord f) (wakeWord l) = 120)) :=
  pair_table f (mem_wakes f) l (mem_wakes l)

theorem ofWord_word (f : Fact) : Fact.ofWord f.word = f := by cases f <;> rfl

theorem wakeOf_word (c : WakeClass) : wakeOf (wakeWord c) = c := by cases c <;> rfl

theorem bitFact_eq (b : Bool) : bitFact b = (Fact.ofBool b).word := by cases b <;> rfl

theorem code_ofCode (j : Judgment) : Judgment.ofCode j.code = j := by cases j <;> rfl

/-! ## Advisory triggers -/

/-- The separation in feet when the gap word `c` is 1. -/
def gapOf (b c : UInt64) : Option Nat := if c = 1 then some b.toNat else none

def triggerOf (t a b c : UInt64) : Trigger :=
  if t = 1 then .sameOrClose (Relation.ofWord a) (gapOf b c)
  else if t = 2 then .crossingDeparture (Fact.ofWord a) (Fact.ofWord b) (Fact.ofWord c)
  else .vfrCrossing (Fact.ofWord a) (Fact.ofWord b)

theorem le_cases4 {w : UInt64} (h : w ≤ 3) : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
  obtain ⟨f, rfl, -⟩ := word_of_le h
  cases f
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inl rfl
  · exact .inr (.inr (.inr rfl))

theorem le_cases2 {w : UInt64} (h : w ≤ 1) : w = 0 ∨ w = 1 := by
  have := UInt64.le_iff_toNat_le.mp h
  simp at this
  rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with e | e
  · exact .inl (UInt64.toNat_inj.mp (by simpa using e))
  · exact .inr (UInt64.toNat_inj.mp (by simpa using e))

theorem near_word {a b c : UInt64} (ha : a ≤ 3) (hc : c ≤ 1) :
    nearW a b c = (near (Relation.ofWord a) (gapOf b c)).word := by
  rcases le_cases4 ha with rfl | rfl | rfl | rfl <;> rcases le_cases2 hc with rfl | rfl <;>
    simp [nearW, near, Relation.ofWord, gapOf, Fact.word]
  by_cases g : b < 2500
  · have : b.toNat < 2500 := by simpa [UInt64.lt_iff_toNat_lt] using g
    simp [g, this]
  · have : ¬b.toNat < 2500 := by simpa [UInt64.lt_iff_toNat_lt] using g
    simp [g, this]

theorem triggerOk_cases {t f l a b c : UInt64} (h : triggerOk t f l a b c = true) :
    catOk f = true ∧ catOk l = true ∧
      ((t = 1 ∧ a ≤ 3 ∧ c ≤ 1) ∨ (t = 2 ∧ a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3) ∨ (t = 3 ∧ a ≤ 3 ∧ b ≤ 3)) := by
  unfold triggerOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨cf, cl⟩, r⟩ := h
  refine ⟨cf, cl, ?_⟩
  split at r
  · next h1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    exact .inl ⟨by simpa using h1, r.1.1.1, r.1.1.2⟩
  split at r
  · next h2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    exact .inr (.inl ⟨by simpa using h2, r.1.1, r.1.2, r.2⟩)
  split at r
  · next h3 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    exact .inr (.inr ⟨by simpa using h3, r.1.1, r.1.2⟩)
  · cases r

theorem trigger_ok {t f l a b c : UInt64} (ok : triggerOk t f l a b c = true) :
    trigger t f l a b c = appCode (if t == 1 then fand (bitFact (listedW f l)) (nearW a b c)
      else if t == 2 then fand (bitFact (crossingLeaderW l)) (fand a (fand b c))
      else fand (bitFact (vfrPairW f l)) (fand a b)) := by
  simp only [trigger, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- The trigger word: 0 exactly when some word is malformed, and otherwise the code of
`Triggered` of the decoded encounter and facts. -/
theorem trigger_spec (t f l a b c : UInt64) :
    (triggerOk t f l a b c = false → trigger t f l a b c = 0) ∧
      (triggerOk t f l a b c = true → ∀ j, trigger t f l a b c = j.code ↔
        Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) j) := by
  refine ⟨fun h => by simp [trigger, h], fun ok j => ?_⟩
  rw [trigger_ok ok]
  obtain ⟨cf, cl, cases⟩ := triggerOk_cases ok
  obtain ⟨fc, rfl, -⟩ := cat_of_ok cf
  obtain ⟨lc, rfl, -⟩ := cat_of_ok cl
  obtain ⟨hl, hc, hv, -⟩ := pair_words fc lc
  simp only [Triggered, wakeOf_word]
  rcases cases with ⟨rfl, ha, hcc⟩ | ⟨rfl, ha, hb, hcc⟩ | ⟨rfl, ha, hb⟩
  · show appCode (fand (bitFact (listedW _ _)) (nearW a b c)) = j.code ↔
      Judged allTrue [Fact.ofBool (decide (Listed fc lc)), near (Relation.ofWord a) (gapOf b c)] j
    rw [near_word ha hcc, hl, bitFact_eq, all2]
  · obtain ⟨x, rfl, -⟩ := word_of_le ha
    obtain ⟨y, rfl, -⟩ := word_of_le hb
    obtain ⟨z, rfl, -⟩ := word_of_le hcc
    show appCode (fand (bitFact (crossingLeaderW _)) (fand x.word (fand y.word z.word))) = j.code ↔
      Judged allTrue [Fact.ofBool (decide (CrossingLeader lc)), Fact.ofWord x.word,
        Fact.ofWord y.word, Fact.ofWord z.word] j
    rw [hc, bitFact_eq, ofWord_word, ofWord_word, ofWord_word, all4]
  · obtain ⟨x, rfl, -⟩ := word_of_le ha
    obtain ⟨y, rfl, -⟩ := word_of_le hb
    show appCode (fand (bitFact (vfrPairW _ _)) (fand x.word y.word)) = j.code ↔
      Judged allTrue [Fact.ofBool (decide (VfrPair fc lc)), Fact.ofWord x.word,
        Fact.ofWord y.word] j
    rw [hv, bitFact_eq, ofWord_word, ofWord_word, all3]

/-! ## The advisory -/

def advisoryOf (to about caution position altitude direction known complete closed : UInt64) :
    Advisory :=
  ⟨Fact.ofWord to, Fact.ofWord about, Fact.ofWord caution, Fact.ofWord position,
    Fact.ofWord altitude, Fact.ofWord direction, Fact.ofWord known, Fact.ofWord complete,
    Fact.ofWord closed⟩

theorem app_word {app : UInt64} (h : app = 1 ∨ app = 4 ∨ app = 5 ∨ app = 6) :
    appFact app = (Judgment.ofCode app).fact.word := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- The advisory words: 0 exactly when some word is malformed, and otherwise the codes of the four
items under the fact of the trigger's judgment `app`. -/
theorem advisory_spec (app to about caution position altitude direction known complete closed :
    UInt64) :
    (advisoryOk app to about caution position altitude direction known complete closed = false →
      advisory app to about caution position altitude direction known complete closed =
        (0, 0, 0, 0)) ∧
    (advisoryOk app to about caution position altitude direction known complete closed = true →
      ∀ j : Judgment,
        let r := advisory app to about caution position altitude direction known complete closed
        let m := advisoryOf to about caution position altitude direction known complete closed
        let a := (Judgment.ofCode app).fact
        (r.1 = j.code ↔ m.Caution a j) ∧ (r.2.1 = j.code ↔ m.Position a j) ∧
          (r.2.2.1 = j.code ↔ m.Altitude a j) ∧ (r.2.2.2 = j.code ↔ m.Direction a j)) := by
  refine ⟨fun h => by simp [advisory, h], fun ok j => ?_⟩
  have ok' := ok
  simp only [advisoryOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨happ, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := ok'
  have ha := app_word (by
    rcases happ with ((h | h) | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h)))
  have run : advisory app to about caution position altitude direction known complete closed =
      (comm (appFact app) (fand to (fand about caution)) complete closed,
        comm (appFact app) (fand to (fand about position)) complete closed,
        comm (fand (appFact app) known) (fand to (fand about altitude)) complete closed,
        comm (appFact app) (fand to (fand about direction)) complete closed) := by
    simp only [advisory, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨f1, rfl, -⟩ := word_of_le h1
  obtain ⟨f2, rfl, -⟩ := word_of_le h2
  obtain ⟨f3, rfl, -⟩ := word_of_le h3
  obtain ⟨f4, rfl, -⟩ := word_of_le h4
  obtain ⟨f5, rfl, -⟩ := word_of_le h5
  obtain ⟨f6, rfl, -⟩ := word_of_le h6
  obtain ⟨f7, rfl, -⟩ := word_of_le h7
  obtain ⟨f8, rfl, -⟩ := word_of_le h8
  obtain ⟨f9, rfl, -⟩ := word_of_le h9
  dsimp only
  simp only [run, ha, advisoryOf, ofWord_word, Advisory.Caution, Advisory.Position,
    Advisory.Altitude, Advisory.Direction, Advisory.given, fand_word, comm_word]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | exact trivial | exact Iff.rfl

/-! ## Separation on a crossing runway -/

def rangeOf (timed lo hi : UInt64) : Option (Nat × Nat) :=
  if timed = 1 then some (lo.toNat, hi.toNat) else none

def separationOf (applies radar closed f l timed lo hi : UInt64) : Separation :=
  ⟨Fact.ofWord applies, Fact.ofWord radar, Fact.ofWord closed, wakeOf f, wakeOf l,
    rangeOf timed lo hi⟩

theorem interval_nat (s lo hi : Nat) (h : lo ≤ hi) :
    ((∀ t, lo ≤ t → t ≤ hi → s ≤ t) ↔ s ≤ lo) ∧ ((∀ t, lo ≤ t → t ≤ hi → t < s) ↔ hi < s) ∧
      (((∃ t, lo ≤ t ∧ t ≤ hi ∧ s ≤ t) ∧ (∃ t, lo ≤ t ∧ t ≤ hi ∧ t < s)) ↔ lo < s ∧ s ≤ hi) := by
  refine ⟨⟨fun a => a lo (Nat.le_refl _) h, fun a t h1 _ => Nat.le_trans a h1⟩,
    ⟨fun a => a hi h (Nat.le_refl _), fun a t _ h2 => Nat.lt_of_le_of_lt h2 a⟩, ?_⟩
  constructor
  · rintro ⟨⟨t, -, h2, h3⟩, ⟨u, h4, -, h6⟩⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨hi, h, Nat.le_refl _, b⟩, ⟨lo, Nat.le_refl _, h, a⟩⟩

theorem method_unlisted {f l : WakeClass} (hreq : Required f l = none) (r : Option (Nat × Nat))
    (iv : Judgment) : IntervalMethod f l r iv ↔ iv = .notApplicable := by
  rcases r with _ | ⟨lo, hi⟩ <;> cases iv <;> simp [IntervalMethod, hreq]

theorem method_missing {f l : WakeClass} {s : Nat} (hreq : Required f l = some s) (iv : Judgment) :
    IntervalMethod f l none iv ↔ iv = .unknown := by
  cases iv <;> simp [IntervalMethod, hreq]

theorem method_range {f l : WakeClass} {s : Nat} (hreq : Required f l = some s) {L H : Nat}
    (hLH : L ≤ H) (iv : Judgment) :
    IntervalMethod f l (some (L, H)) iv ↔
      (iv = .met ∧ s ≤ L) ∨ (iv = .failed ∧ H < s) ∨ (iv = .unknown ∧ L < s ∧ s ≤ H) := by
  obtain ⟨m1, m2, m3⟩ := interval_nat s L H hLH
  cases iv <;> simp [IntervalMethod, hreq, hLH, m1, m2, m3]

theorem iv_some {f l : WakeClass} {s : Nat} (hreq : Required f l = some s) {w : UInt64}
    (hw : w.toNat = s) (hs : 0 < s) {timed lo hi : UInt64}
    (ht : (timed = 0 ∧ lo = 0 ∧ hi = 0) ∨ (timed = 1 ∧ lo ≤ hi)) :
    ∃ iv, ivW w timed lo hi = iv.code ∧
      ∀ iv', IntervalMethod f l (rangeOf timed lo hi) iv' ↔ iv' = iv := by
  have w0 : (w == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    rw [e] at hw
    simp at hw
    omega
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hlh⟩
  · refine ⟨.unknown, by simp [ivW, w0]; rfl, fun iv' => ?_⟩
    simp only [rangeOf, show ((0 : UInt64) = 1) = False from by decide, ↓reduceIte]
    exact method_missing hreq iv'
  · have hLH : lo.toNat ≤ hi.toNat := UInt64.le_iff_toNat_le.mp hlh
    simp only [rangeOf, ↓reduceIte, method_range hreq hLH]
    by_cases a : w ≤ lo
    · have a' : s ≤ lo.toNat := by rw [← hw]; exact UInt64.le_iff_toNat_le.mp a
      refine ⟨.met, by simp [ivW, w0, a]; rfl, fun iv' => ?_⟩
      constructor
      · rintro (⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩)
        · exact e
        · omega
        · omega
      · rintro rfl
        exact .inl ⟨rfl, a'⟩
    · have a' : lo.toNat < s := by
        rw [← hw]
        exact UInt64.lt_iff_toNat_lt.mp (by simpa using a)
      by_cases b : hi < w
      · have b' : hi.toNat < s := by rw [← hw]; exact UInt64.lt_iff_toNat_lt.mp b
        refine ⟨.failed, by simp [ivW, w0, a, b]; rfl, fun iv' => ?_⟩
        constructor
        · rintro (⟨-, h⟩ | ⟨e, -⟩ | ⟨-, -, h⟩)
          · omega
          · exact e
          · omega
        · rintro rfl
          exact .inr (.inl ⟨rfl, b'⟩)
      · have b' : s ≤ hi.toNat := by
          rw [← hw]
          exact UInt64.le_iff_toNat_le.mp (by simpa using b)
        refine ⟨.unknown, by simp [ivW, w0, a, b]; rfl, fun iv' => ?_⟩
        constructor
        · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨e, -⟩)
          · omega
          · omega
          · exact e
        · rintro rfl
          exact .inr (.inr ⟨rfl, a', b'⟩)

/-- The interval test: the code of the unique judgment of `IntervalMethod`. -/
theorem iv_spec (f l : WakeClass) {timed lo hi : UInt64}
    (ht : (timed = 0 ∧ lo = 0 ∧ hi = 0) ∨ (timed = 1 ∧ lo ≤ hi)) :
    ∃ iv, ivW (requiredW (wakeWord f) (wakeWord l)) timed lo hi = iv.code ∧
      ∀ iv', IntervalMethod f l (rangeOf timed lo hi) iv' ↔ iv' = iv := by
  obtain ⟨-, -, -, req⟩ := pair_words f l
  rcases req with ⟨hn, hw⟩ | ⟨hn, hw⟩ | ⟨hn, hw⟩ <;> rw [hw]
  · exact ⟨.notApplicable, rfl, method_unlisted hn _⟩
  · exact iv_some hn rfl (by decide) ht
  · exact iv_some hn rfl (by decide) ht

theorem separationOk_cases {applies radar closed f l timed lo hi : UInt64}
    (h : separationOk applies radar closed f l timed lo hi = true) :
    applies ≤ 3 ∧ radar ≤ 3 ∧ closed ≤ 3 ∧ catOk f = true ∧ catOk l = true ∧
      ((timed = 0 ∧ lo = 0 ∧ hi = 0) ∨ (timed = 1 ∧ lo ≤ hi)) := by
  unfold separationOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, hr⟩, hc⟩, hf⟩, hl⟩, ht⟩, hb⟩ := h
  refine ⟨ha, hr, hc, hf, hl, ?_⟩
  rcases le_cases2 ht with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb
    exact .inl ⟨rfl, hb⟩
  · simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hb
    exact .inr ⟨rfl, hb⟩

/-- The separation words: 0 exactly when some word is malformed, and otherwise the codes of the
radar method, the interval method, and the duty of the decoded encounter. -/
theorem separation_spec (applies radar closed f l timed lo hi : UInt64) :
    (separationOk applies radar closed f l timed lo hi = false →
      separation applies radar closed f l timed lo hi = (0, 0, 0)) ∧
    (separationOk applies radar closed f l timed lo hi = true → ∀ j : Judgment,
      let r := separation applies radar closed f l timed lo hi
      let s := separationOf applies radar closed f l timed lo hi
      (r.1 = j.code ↔ s.Radar j) ∧ (r.2.1 = j.code ↔ s.Interval j) ∧
        (r.2.2 = j.code ↔ s.Duty j)) := by
  refine ⟨fun h => by simp [separation, h], fun ok j => ?_⟩
  obtain ⟨ha, hr, hc, hf, hl, ht⟩ := separationOk_cases ok
  have run : separation applies radar closed f l timed lo hi =
      (radarW applies radar closed, intervalW applies (ivW (requiredW f l) timed lo hi),
        dutyW applies radar closed (ivW (requiredW f l) timed lo hi)) := by
    simp only [separation, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨fc, rfl, -⟩ := cat_of_ok hf
  obtain ⟨lc, rfl, -⟩ := cat_of_ok hl
  obtain ⟨iv, hiv, uniq⟩ := iv_spec fc lc ht
  obtain ⟨x, rfl, -⟩ := word_of_le ha
  obtain ⟨y, rfl, -⟩ := word_of_le hr
  obtain ⟨z, rfl, -⟩ := word_of_le hc
  dsimp only
  simp only [run, hiv, separationOf, ofWord_word, wakeOf_word, Separation.Radar,
    Separation.Interval, Separation.Duty, radar_word, interval_word, duty_word]
  refine ⟨by first | exact trivial | exact Iff.rfl,
    ⟨fun h => ⟨iv, (uniq iv).mpr rfl, h⟩, fun ⟨iv', m, h⟩ => ?_⟩,
    ⟨fun h => ⟨iv, (uniq iv).mpr rfl, h⟩, fun ⟨iv', m, h⟩ => ?_⟩⟩
  · rw [(uniq iv').mp m] at h; exact h
  · rw [(uniq iv').mp m] at h; exact h

/-! ## Visual separation -/

def visualOf (applies instructions advisories complete closed : UInt64) : Visual :=
  ⟨Fact.ofWord applies, Fact.ofWord instructions, Fact.ofWord advisories, Fact.ofWord complete,
    Fact.ofWord closed⟩

theorem visual_spec (applies instructions advisories complete closed : UInt64) :
    (¬(applies ≤ 3 ∧ instructions ≤ 3 ∧ advisories ≤ 3 ∧ complete ≤ 3 ∧ closed ≤ 3) →
      visual applies instructions advisories complete closed = (0, 0)) ∧
    ((applies ≤ 3 ∧ instructions ≤ 3 ∧ advisories ≤ 3 ∧ complete ≤ 3 ∧ closed ≤ 3) →
      ∀ j : Judgment,
        let r := visual applies instructions advisories complete closed
        let v := visualOf applies instructions advisories complete closed
        (r.1 = j.code ↔ v.Instructions j) ∧ (r.2 = j.code ↔ v.Advisories j)) := by
  constructor
  · intro h
    have h' : (decide (applies ≤ 3) && decide (instructions ≤ 3) && decide (advisories ≤ 3) &&
        decide (complete ≤ 3) && decide (closed ≤ 3)) = false := by
      cases e : (decide (applies ≤ 3) && decide (instructions ≤ 3) && decide (advisories ≤ 3) &&
          decide (complete ≤ 3) && decide (closed ≤ 3))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        exact absurd ⟨e.1.1.1.1, e.1.1.1.2, e.1.1.2, e.1.2, e.2⟩ h
    simp [visual, h']
  · rintro ⟨h1, h2, h3, h4, h5⟩ j
    obtain ⟨a, rfl, -⟩ := word_of_le h1
    obtain ⟨b, rfl, -⟩ := word_of_le h2
    obtain ⟨c, rfl, -⟩ := word_of_le h3
    obtain ⟨d, rfl, -⟩ := word_of_le h4
    obtain ⟨e, rfl, -⟩ := word_of_le h5
    dsimp only
    simp only [visual, h1, h2, h3, h4, h5, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, visualOf, ofWord_word, Visual.Instructions,
      Visual.Advisories, comm_word]
    refine ⟨?_, ?_⟩ <;> first | exact trivial | exact Iff.rfl

/-! ## Runway and wind on a military clearance -/

def windOf (military kind addressed runway direction velocity calm counts complete : UInt64) :
    Wind :=
  ⟨Fact.ofWord military, Kind.ofWord kind, Fact.ofWord addressed, Fact.ofWord runway,
    Fact.ofWord direction, Fact.ofWord velocity, Fact.ofWord calm, Fact.ofWord counts,
    Fact.ofWord complete⟩

theorem kind_word {k : UInt64} (h : k ≤ 7) : listedKind k = (Kind.ofWord k).listed.word := by
  have := UInt64.le_iff_toNat_le.mp h
  have e : k = (k.toNat).toUInt64 := by simp
  simp at this
  rcases (show k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
      k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 by omega) with
    h | h | h | h | h | h | h | h <;> rw [h] at e <;> subst e <;> rfl

theorem wind_spec (military kind addressed runway direction velocity calm counts complete :
    UInt64) :
    (windOk military kind addressed runway direction velocity calm counts complete = false →
      wind military kind addressed runway direction velocity calm counts complete = (0, 0, 0)) ∧
    (windOk military kind addressed runway direction velocity calm counts complete = true →
      ∀ j : Judgment,
        let r := wind military kind addressed runway direction velocity calm counts complete
        let w := windOf military kind addressed runway direction velocity calm counts complete
        (r.1 = j.code ↔ w.Runway j) ∧ (r.2.1 = j.code ↔ w.Direction j) ∧
          (r.2.2 = j.code ↔ w.Velocity j)) := by
  refine ⟨fun h => by simp [wind, h], fun ok j => ?_⟩
  have ok' := ok
  simp only [windOk, Bool.and_eq_true, decide_eq_true_eq] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, hk⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := ok'
  have run : wind military kind addressed runway direction velocity calm counts complete =
      (comm (fand military (fand (listedKind kind) addressed)) runway complete 1,
        comm (fand military (fand (listedKind kind) addressed))
          (forW direction (fand calm counts)) complete 1,
        comm (fand military (fand (listedKind kind) addressed))
          (forW velocity (fand calm counts)) complete 1) := by
    simp only [wind, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hkw := kind_word hk
  obtain ⟨a, rfl, -⟩ := word_of_le h1
  obtain ⟨c, rfl, -⟩ := word_of_le h3
  obtain ⟨d, rfl, -⟩ := word_of_le h4
  obtain ⟨e, rfl, -⟩ := word_of_le h5
  obtain ⟨g, rfl, -⟩ := word_of_le h6
  obtain ⟨m, rfl, -⟩ := word_of_le h7
  obtain ⟨n, rfl, -⟩ := word_of_le h8
  obtain ⟨p, rfl, -⟩ := word_of_le h9
  dsimp only
  simp only [run, hkw, show (1 : UInt64) = Fact.yes.word from rfl, windOf, ofWord_word,
    Wind.Runway, Wind.Direction, Wind.Velocity, Wind.required, Wind.calmWind, fand_word,
    forW_word, comm_word]
  refine ⟨?_, ?_, ?_⟩ <;> first | exact trivial | exact Iff.rfl

/-! ## Assistance while withholding a landing clearance -/

def assistOf (withholding extent provided closed violation : UInt64) : Assist :=
  ⟨Fact.ofWord withholding, Fact.ofWord extent, Fact.ofWord provided, Fact.ofWord closed,
    Fact.ofWord violation⟩

theorem assist_spec (withholding extent provided closed violation : UInt64) :
    (¬(withholding ≤ 3 ∧ extent ≤ 3 ∧ provided ≤ 3 ∧ closed ≤ 3 ∧ violation ≤ 3) →
      assist withholding extent provided closed violation = 0) ∧
    ((withholding ≤ 3 ∧ extent ≤ 3 ∧ provided ≤ 3 ∧ closed ≤ 3 ∧ violation ≤ 3) →
      ∀ j : Judgment, assist withholding extent provided closed violation = j.code ↔
        (assistOf withholding extent provided closed violation).Duty j) := by
  constructor
  · intro h
    have h' : (decide (withholding ≤ 3) && decide (extent ≤ 3) && decide (provided ≤ 3) &&
        decide (closed ≤ 3) && decide (violation ≤ 3)) = false := by
      cases e : (decide (withholding ≤ 3) && decide (extent ≤ 3) && decide (provided ≤ 3) &&
          decide (closed ≤ 3) && decide (violation ≤ 3))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        exact absurd ⟨e.1.1.1.1, e.1.1.1.2, e.1.1.2, e.1.2, e.2⟩ h
    simp [assist, h']
  · rintro ⟨h1, h2, h3, h4, h5⟩ j
    obtain ⟨a, rfl, -⟩ := word_of_le h1
    obtain ⟨b, rfl, -⟩ := word_of_le h2
    obtain ⟨c, rfl, -⟩ := word_of_le h3
    obtain ⟨d, rfl, -⟩ := word_of_le h4
    simp only [assist, h1, h2, h3, h4, h5, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, assistOf, ofWord_word, Assist.Duty, assist_word]

/-- An apparent violation by the pilot changes no judgment of the assistance. -/
theorem violation_ignored (withholding extent provided closed v v' : UInt64) (hv : v ≤ 3)
    (hv' : v' ≤ 3) :
    assist withholding extent provided closed v = assist withholding extent provided closed v' := by
  simp [assist, hv, hv']

/-! ## Every valid call answers a judgment -/

theorem judge_codes :
    (∀ r ∈ facts4, ∀ d ∈ facts4, ∀ c ∈ facts4, ∀ l ∈ facts4,
      ∃ j ∈ judgments, comm r.word d.word c.word l.word = j.code) ∧
    (∀ a ∈ facts4, ∀ r ∈ facts4, ∀ l ∈ facts4, ∃ j ∈ judgments, radarW a.word r.word l.word = j.code) ∧
    (∀ a ∈ facts4, ∀ iv ∈ judgments, ∃ j ∈ judgments, intervalW a.word iv.code = j.code) ∧
    (∀ a ∈ facts4, ∀ r ∈ facts4, ∀ l ∈ facts4, ∀ iv ∈ judgments,
      ∃ j ∈ judgments, dutyW a.word r.word l.word iv.code = j.code) ∧
    (∀ w ∈ facts4, ∀ e ∈ facts4, ∀ p ∈ facts4, ∀ l ∈ facts4,
      ∃ j ∈ judgments, assistW w.word e.word p.word l.word = j.code) := by
  decide +kernel

theorem appCode_cases (x : UInt64) :
    appCode x = Judgment.met.code ∨ appCode x = Judgment.notApplicable.code ∨
      appCode x = Judgment.inconsistent.code ∨ appCode x = Judgment.unknown.code := by
  unfold appCode
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  split
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

/-- A valid call of `trigger` answers a judgment, met, not applicable, inconsistent, or
unknown. -/
theorem trigger_answers {t f l a b c : UInt64} (ok : triggerOk t f l a b c = true) :
    ∃ jt : Judgment, trigger t f l a b c = jt.code ∧
      (jt = .met ∨ jt = .notApplicable ∨ jt = .inconsistent ∨ jt = .unknown) := by
  rw [trigger_ok ok]
  rcases appCode_cases (if t == 1 then fand (bitFact (listedW f l)) (nearW a b c)
      else if t == 2 then fand (bitFact (crossingLeaderW l)) (fand a (fand b c))
      else fand (bitFact (vfrPairW f l)) (fand a b)) with h | h | h | h
  · exact ⟨_, h, .inl rfl⟩
  · exact ⟨_, h, .inr (.inl rfl)⟩
  · exact ⟨_, h, .inr (.inr (.inl rfl))⟩
  · exact ⟨_, h, .inr (.inr (.inr rfl))⟩

/-- The advisory on the reply of the trigger: for valid words, the trigger's judgment `jt` is
`Triggered` of the encounter, and the four items are judged under its fact. -/
theorem advisory_after_trigger (t f l a b c to about caution position altitude direction known
    complete closed : UInt64) (tok : triggerOk t f l a b c = true)
    (aok : to ≤ 3 ∧ about ≤ 3 ∧ caution ≤ 3 ∧ position ≤ 3 ∧ altitude ≤ 3 ∧ direction ≤ 3 ∧
      known ≤ 3 ∧ complete ≤ 3 ∧ closed ≤ 3) :
    ∃ jt : Judgment, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt ∧ ∀ j : Judgment,
      let r := advisory (trigger t f l a b c) to about caution position altitude direction known
        complete closed
      let m := advisoryOf to about caution position altitude direction known complete closed
      (r.1 = j.code ↔ m.Caution jt.fact j) ∧ (r.2.1 = j.code ↔ m.Position jt.fact j) ∧
        (r.2.2.1 = j.code ↔ m.Altitude jt.fact j) ∧ (r.2.2.2 = j.code ↔ m.Direction jt.fact j) := by
  obtain ⟨jt, ht, hjt⟩ := trigger_answers tok
  refine ⟨jt, ((trigger_spec t f l a b c).2 tok jt).mp ht, fun j => ?_⟩
  have aok' : advisoryOk (trigger t f l a b c) to about caution position altitude direction known
      complete closed = true := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := aok
    rw [ht]
    rcases hjt with rfl | rfl | rfl | rfl <;>
      simp [advisoryOk, Judgment.code, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have := (advisory_spec (trigger t f l a b c) to about caution position altitude direction known
    complete closed).2 aok' j
  rw [ht, code_ofCode] at this
  rw [ht]
  exact this

/-! ## What met and failed rest on -/

/-- A communication duty is met only when required and given are established, failed only when
required, the record complete, and the opportunity closed are established and given is excluded,
and pending only when given and closed are excluded: missing or conflicting evidence gives
neither. -/
theorem communication_meaning : ∀ r ∈ facts4, ∀ d ∈ facts4, ∀ c ∈ facts4, ∀ l ∈ facts4,
    (Judged communication [r, d, c, l] .met ↔ r = .yes ∧ d = .yes) ∧
    (Judged communication [r, d, c, l] .failed ↔ r = .yes ∧ d = .no ∧ c = .yes ∧ l = .yes) ∧
    (Judged communication [r, d, c, l] .pending ↔ r = .yes ∧ d = .no ∧ l = .no) ∧
    (Judged communication [r, d, c, l] .notApplicable ↔ r = .no) := by
  decide +kernel

theorem radar_meaning : ∀ a ∈ facts4, ∀ r ∈ facts4, ∀ l ∈ facts4,
    (Judged radarRule [a, r, l] .met ↔ a = .yes ∧ r = .yes) ∧
    (Judged radarRule [a, r, l] .failed ↔ a = .yes ∧ r = .no ∧ l = .yes) ∧
    (Judged radarRule [a, r, l] .pending ↔ a = .yes ∧ r = .no ∧ l = .no) := by
  decide +kernel

theorem duty_meaning : ∀ a ∈ facts4, ∀ r ∈ facts4, ∀ l ∈ facts4, ∀ iv ∈ judgments,
    (Judged (separationRule iv) [a, r, l] .met ↔ a = .yes ∧ (r = .yes ∨ iv = .met)) ∧
    (Judged (separationRule iv) [a, r, l] .failed ↔
      a = .yes ∧ r = .no ∧ l = .yes ∧ ¬(iv = .met) ∧ ¬(iv = .unknown)) ∧
    (Judged (separationRule iv) [a, r, l] .pending ↔
      a = .yes ∧ r = .no ∧ l = .no ∧ ¬(iv = .met) ∧ ¬(iv = .unknown)) := by
  decide +kernel

theorem assist_meaning : ∀ w ∈ facts4, ∀ e ∈ facts4, ∀ p ∈ facts4, ∀ l ∈ facts4,
    (Judged assistRule [w, e, p, l] .met ↔ w = .yes ∧ e = .yes ∧ p = .yes) ∧
    (Judged assistRule [w, e, p, l] .failed ↔ w = .yes ∧ e = .yes ∧ p = .no ∧ l = .yes) ∧
    (Judged assistRule [w, e, p, l] .pending ↔ w = .yes ∧ (e = .no ∨ p = .no) ∧ l = .no) := by
  decide +kernel

theorem trigger_meaning : ∀ a ∈ facts4, ∀ b ∈ facts4, ∀ c ∈ facts4, ∀ d ∈ facts4,
    (Judged allTrue [a, b] .met ↔ a = .yes ∧ b = .yes) ∧
    (Judged allTrue [a, b] .notApplicable ↔ a = .no ∨ b = .no) ∧
    (Judged allTrue [a, b, c] .met ↔ a = .yes ∧ b = .yes ∧ c = .yes) ∧
    (Judged allTrue [a, b, c] .notApplicable ↔ a = .no ∨ b = .no ∨ c = .no) ∧
    (Judged allTrue [a, b, c, d] .met ↔ a = .yes ∧ b = .yes ∧ c = .yes ∧ d = .yes) ∧
    (Judged allTrue [a, b, c, d] .notApplicable ↔ a = .no ∨ b = .no ∨ c = .no ∨ d = .no) := by
  decide +kernel

/-! ## Every rule has a judgment -/

theorem readings_nonempty : ∀ fs : List Fact, ∃ x, x ∈ readings fs
  | [] => ⟨[], by simp [readings]⟩
  | f :: fs => by
    obtain ⟨x, hx⟩ := readings_nonempty fs
    have hb : ∃ b, b ∈ f.readings := by cases f <;> exact ⟨_, List.mem_cons_self⟩
    obtain ⟨b, hb⟩ := hb
    exact ⟨b :: x, by simp only [readings, List.mem_flatMap, List.mem_map]; exact ⟨b, hb, x, hx, rfl⟩⟩

/-- Every rule over any facts has a judgment, so no valid call answers 0. -/
theorem judged_exists (r : List Bool → Judgment) (fs : List Fact) : ∃ j, Judged r fs j := by
  obtain ⟨x, hx⟩ := readings_nonempty fs
  by_cases h : ∀ y ∈ readings fs, r y = r x
  · exact ⟨r x, .inl h⟩
  · have d : ∃ y ∈ readings fs, r y ≠ r x := by
      refine Decidable.byContradiction fun c => h fun y hy => ?_
      exact Decidable.byContradiction fun n => c ⟨y, hy, n⟩
    obtain ⟨y, hy, ne⟩ := d
    by_cases c : Fact.conflict ∈ fs
    · exact ⟨.inconsistent, .inr ⟨⟨y, hy, x, hx, ne⟩, .inl ⟨rfl, c⟩⟩⟩
    · exact ⟨.unknown, .inr ⟨⟨y, hy, x, hx, ne⟩, .inr ⟨rfl, c⟩⟩⟩

theorem code_ne (j : Judgment) : j.code ≠ 0 := by cases j <;> decide

theorem nonzero_of {w : UInt64} {P : Judgment → Prop} (h : ∀ j, w = j.code ↔ P j)
    (e : ∃ j, P j) : w ≠ 0 := by
  obtain ⟨j, hj⟩ := e
  rw [(h j).mpr hj]
  exact code_ne j

#print axioms comm_word
#print axioms trigger_spec
#print axioms advisory_spec
#print axioms iv_spec
#print axioms separation_spec
#print axioms visual_spec
#print axioms wind_spec
#print axioms assist_spec
#print axioms violation_ignored
#print axioms advisory_after_trigger
#print axioms judged_exists
#print axioms communication_meaning
#print axioms radar_meaning
#print axioms duty_meaning
#print axioms assist_meaning

end Demos.ATC.ArrivalDuty
