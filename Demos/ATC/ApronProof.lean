module

public import Demos.ATC.Apron

@[expose] public section

/-! The checker agrees with the specification over every history.  `run_represents` relates the
board after a history to the specification's facts, `decide_iff` gives each finding its meaning,
and `clean_iff` states that a proposal is clean exactly when the entry is authorized.  The
remaining theorems state the specification's guarantees. -/

namespace Demos.ATC.Apron

variable {a : Airport} {h : List Fact} {b : Board} {p q : Party} {pl r : Place} {i : Item}
  {f : Fact}

/-! ## Histories -/

theorem since_cons (x : Fact) (stop : Fact → Prop) (f : Fact) (h : List Fact) :
    Since x stop (f :: h) ↔ f = x ∨ (¬ stop f ∧ Since x stop h) := by
  constructor
  · rintro ⟨newer, older, eq, absent⟩
    cases newer with
    | nil =>
      have e := List.cons.inj eq
      exact .inl e.1
    | cons z newer =>
      have e := List.cons.inj eq
      rw [e.1]
      exact .inr ⟨absent z (.head _), newer, older, e.2, fun y m => absent y (.tail _ m)⟩
  · rintro (rfl | ⟨ne, newer, older, rfl, absent⟩)
    · exact ⟨[], h, rfl, fun _ m => nomatch m⟩
    · refine ⟨f :: newer, older, rfl, fun y m => ?_⟩
      cases m with
      | head => exact ne
      | tail _ m => exact absent y m

theorem since_nil (x : Fact) (stop : Fact → Prop) : ¬ Since x stop [] := by
  rintro ⟨newer, older, eq, _⟩
  cases newer <;> cases eq

theorem latest_cons (key : Grant → Prop) (ok : List Fact → Grant → Prop)
    (ends : List Fact → Fact → Prop) (f : Fact) (h : List Fact) :
    Latest key ok ends (f :: h) ↔
      (∃ g, f = .grant g ∧ key g ∧ ok h g) ∨ (Latest key ok ends h ∧ ¬ ends h f) := by
  constructor
  · rintro ⟨newer, g, older, eq, k, o, live⟩
    cases newer with
    | nil =>
      have e := List.cons.inj eq
      rw [e.2] at *
      exact .inl ⟨g, e.1, k, o⟩
    | cons z newer =>
      have e := List.cons.inj eq
      refine .inr ⟨⟨newer, g, older, e.2, k, o, fun front x back m =>
        live (z :: front) x back (by rw [m]; rfl)⟩, ?_⟩
      rw [e.1, e.2]
      exact live [] z newer rfl
  · rintro (⟨g, rfl, k, o⟩ | ⟨⟨newer, g, older, rfl, k, o, live⟩, no⟩)
    · exact ⟨[], g, h, rfl, k, o, fun front _ _ m => by cases front <;> cases m⟩
    · refine ⟨f :: newer, g, older, rfl, k, o, fun front x back m => ?_⟩
      cases front with
      | nil =>
        have e := List.cons.inj m
        rw [← e.1, ← e.2]
        exact no
      | cons z front => exact live front x back (List.cons.inj m).2

theorem latest_nil (key : Grant → Prop) (ok : List Fact → Grant → Prop)
    (ends : List Fact → Fact → Prop) : ¬ Latest key ok ends [] := by
  rintro ⟨newer, g, older, eq, _⟩
  cases newer <;> cases eq

theorem recent_cons (starts stops : List Fact → Fact → Prop) (f : Fact) (h : List Fact) :
    Recent starts stops (f :: h) ↔ starts h f ∨ (Recent starts stops h ∧ ¬ stops h f) := by
  constructor
  · rintro ⟨newer, x, older, eq, st, live⟩
    cases newer with
    | nil =>
      have e := List.cons.inj eq
      rw [e.1, e.2]
      exact .inl st
    | cons z newer =>
      have e := List.cons.inj eq
      refine .inr ⟨⟨newer, x, older, e.2, st, fun front y back m =>
        live (z :: front) y back (by rw [m]; rfl)⟩, ?_⟩
      rw [e.1, e.2]
      exact live [] z newer rfl
  · rintro (st | ⟨⟨newer, x, older, rfl, st, live⟩, no⟩)
    · exact ⟨[], f, h, rfl, st, fun front _ _ m => by cases front <;> cases m⟩
    · refine ⟨f :: newer, x, older, rfl, st, fun front y back m => ?_⟩
      cases front with
      | nil =>
        have e := List.cons.inj m
        rw [← e.1, ← e.2]
        exact no
      | cons z front => exact live front y back (List.cons.inj m).2

theorem recent_nil (starts stops : List Fact → Fact → Prop) : ¬ Recent starts stops [] := by
  rintro ⟨newer, x, older, eq, _⟩
  cases newer <;> cases eq

/-- Two conditions that agree on the selected grants give equivalent statements. -/
theorem latest_congr {key : Grant → Prop} {ok ok' : List Fact → Grant → Prop}
    {ends : List Fact → Fact → Prop} (same : ∀ older g, key g → (ok older g ↔ ok' older g)) :
    ∀ h, Latest key ok ends h ↔ Latest key ok' ends h := by
  intro h
  constructor
  · rintro ⟨newer, g, older, eq, k, o, live⟩
    exact ⟨newer, g, older, eq, k, (same older g k).mp o, live⟩
  · rintro ⟨newer, g, older, eq, k, o, live⟩
    exact ⟨newer, g, older, eq, k, (same older g k).mpr o, live⟩

/-- Two selections of the latest grant by conditions that both imply `T` pick the same grant,
when every later grant that meets `T` ends a selection. -/
theorem latest_same {key : Grant → Prop} {T ok₁ ok₂ : List Fact → Grant → Prop}
    {ends : List Fact → Fact → Prop} (t₁ : ∀ older g, ok₁ older g → T older g)
    (t₂ : ∀ older g, ok₂ older g → T older g)
    (e : ∀ older g, key g → T older g → ends older (.grant g)) :
    ∀ h, Latest key ok₁ ends h → Latest key ok₂ ends h →
      Latest key (fun older g => ok₁ older g ∧ ok₂ older g) ends h
  | [], x, _ => absurd x (latest_nil _ _ _)
  | f :: h, x, y => by
    rcases (latest_cons _ _ _ f h).mp x with ⟨g, rfl, k, o₁⟩ | ⟨x', n⟩
    · rcases (latest_cons _ _ _ _ h).mp y with ⟨g', e', _, o₂⟩ | ⟨_, n'⟩
      · cases e'
        exact (latest_cons _ _ _ _ h).mpr (.inl ⟨g, rfl, k, o₁, o₂⟩)
      · exact absurd (e h g k (t₁ h g o₁)) n'
    · rcases (latest_cons _ _ _ f h).mp y with ⟨g', rfl, k', o₂⟩ | ⟨y', _⟩
      · exact absurd (e h g' k' (t₂ h g' o₂)) n
      · exact (latest_cons _ _ _ f h).mpr (.inr ⟨latest_same t₁ t₂ e h x' y', n⟩)

theorem present_cons (f : Fact) (h : List Fact) (p : Party) (pl : Place) :
    Present (f :: h) p pl ↔ f = .enter p pl ∨ (f ≠ .clear p pl ∧ Present h p pl) :=
  since_cons _ _ f h

theorem radio_cons (f : Fact) (h : List Fact) (p : Party) :
    Radio (f :: h) p ↔ f = .radio p ∨ (f ≠ .loseRadio p ∧ Radio h p) :=
  since_cons _ _ f h

theorem trained_cons (f : Fact) (h : List Fact) (p : Party) :
    Trained (f :: h) p ↔ f = .trained p true ∨ (f ≠ .trained p false ∧ Trained h p) :=
  since_cons _ _ f h

theorem located_cons (f : Fact) (h : List Fact) (p : Party) :
    Located (f :: h) p ↔ f = .locate p ∨ (¬ Moves p f ∧ Located h p) :=
  since_cons _ _ f h

theorem accompanied_cons (f : Fact) (h : List Fact) (p : Party) (pl : Place) :
    Accompanied (f :: h) p pl ↔ f = .accompany p pl ∨
      (¬ (f = .loseEscort p ∨ f = .clear p pl ∨ f = .clear .escort pl ∨ f = .enter .escort pl) ∧
        Accompanied h p pl) :=
  since_cons _ _ f h

theorem complies_cons (f : Fact) (h : List Fact) (p : Party) :
    Complies (f :: h) p ↔ f = .compliance p true ∨
      (¬ (f = .compliance p false ∨
        f = .enter p .movement ∨ f = .clear p .movement ∨ f = .revoke p .movement .instruction ∨
        ∃ g, f = .grant g ∧ Key p .movement .instruction g) ∧ Complies h p) :=
  since_cons _ _ f h

theorem effective_cons (a : Airport) (f : Fact) (h : List Fact) (p : Party) (pl : Place)
    (i : Item) :
    Effective a (f :: h) p pl i ↔
      (∃ g, f = .grant g ∧ Key p pl i g ∧ Valid a h g) ∨
        (Effective a h p pl i ∧ ¬ Ends a p pl i h f) :=
  latest_cons _ _ _ f h

theorem contested_cons (a : Airport) (f : Fact) (h : List Fact) (p : Party) (pl : Place)
    (i : Item) :
    Contested a (f :: h) p pl i ↔
      (f = .dispute p pl i ∨ ∃ g, f = .grant g ∧ Key p pl i g ∧ ¬ Trusted a h g) ∨
        (Contested a h p pl i ∧ ¬ (f = .resolve p pl i ∨
          ∃ g, f = .grant g ∧ Key p pl i g ∧ Trusted a h g)) :=
  recent_cons _ _ f h

theorem holds_cons (a : Airport) (f : Fact) (h : List Fact) (p : Party) (P : Terms → Prop) :
    Holds a (f :: h) p P ↔
      (∃ g, f = .grant g ∧ Key p .movement .instruction g ∧ Valid a h g ∧ P g.terms) ∨
        (Holds a h p P ∧ ¬ Ends a p .movement .instruction h f) :=
  latest_cons _ _ _ f h

theorem following_cons (a : Airport) (f : Fact) (h : List Fact) (p : Party) :
    Following a (f :: h) p ↔
      (∃ g, f = .grant g ∧ Key p .movement .instruction g ∧ (Trusted a h g ∧ g.follows = true)) ∨
        (Following a h p ∧ ¬ Ends a p .movement .instruction h f) :=
  latest_cons _ _ _ f h

theorem foreign_cons (a : Airport) (f : Fact) (h : List Fact) (p : Party) :
    Foreign a (f :: h) p ↔
      (∃ g, f = .grant g ∧ Key p .movement .instruction g ∧
          (Trusted a h g ∧ g.follows = true ∧ Outside a h g)) ∨
        (Foreign a h p ∧ ¬ Ends a p .movement .instruction h f) :=
  latest_cons _ _ _ f h

theorem followed_cons (a : Airport) (f : Fact) (h : List Fact) (p q : Party) :
    Followed a (f :: h) p q ↔
      (∃ g, f = .grant g ∧ Key p .movement .instruction g ∧ Valid a h g ∧ g.follows = true ∧
          g.leader = q) ∨
        (Followed a h p q ∧ ¬ (Ends a p .movement .instruction h f ∨ f = .clear q .movement ∨
          Ends a q .movement .instruction h f)) :=
  latest_cons _ _ _ f h

/-- A direct instruction is a held instruction that is not a following one. -/
theorem direct_iff (a : Airport) (h : List Fact) (q : Party) :
    Direct a h q ↔ Holds a h q (fun t => t.follows = false) := by
  apply latest_congr
  intro older g _
  unfold Valid
  constructor
  · rintro ⟨t, nf⟩
    exact ⟨⟨t, fun _ yes => absurd (nf.symm.trans yes) Bool.false_ne_true⟩, nf⟩
  · rintro ⟨⟨t, _⟩, nf⟩
    exact ⟨t, nf⟩

theorem unresolved_cons (a : Airport) (f : Fact) (h : List Fact) (p : Party) (pl : Place) :
    Unresolved a (f :: h) p pl ↔
      (f = .enter p pl ∧ ¬ Present h p pl ∧ ¬ Authorized a h p pl) ∨
        (f ≠ .clear p pl ∧ Unresolved a h p pl) := by
  constructor
  · rintro ⟨newer, older, eq, out, un, absent⟩
    cases newer with
    | nil =>
      have e := List.cons.inj eq
      rw [e.2] at *
      exact .inl ⟨e.1, out, un⟩
    | cons z newer =>
      have e := List.cons.inj eq
      rw [e.1]
      exact .inr ⟨fun x => absent (x ▸ .head _), newer, older, e.2, out, un,
        fun m => absent (.tail _ m)⟩
  · rintro (⟨rfl, out, un⟩ | ⟨ne, newer, older, rfl, out, un, absent⟩)
    · exact ⟨[], h, rfl, out, un, fun m => nomatch m⟩
    · refine ⟨f :: newer, older, rfl, out, un, fun m => ?_⟩
      cases m with
      | head => exact ne rfl
      | tail _ m => exact absent m

/-! ## The board's parts -/

theorem Places.has_put (s : Places) (pl r : Place) (v : Bool) :
    (s.put pl v).has r = if r = pl then v else s.has r := by
  cases pl <;> cases r <;> rfl

theorem Items.get_mark (s : Items) (i j : Item) (v : Bool) :
    (s.mark i v).get j = if j = i then v else s.get j := by
  cases i <;> cases j <;> rfl

theorem Items.get_keep (s : Items) (a : Airport) (j : Item) :
    (s.keep a).get j = (s.get j && a.lasts j) := by
  cases j <;> first | rfl | simp [Items.keep, Items.get, Airport.lasts]

/-- The board agrees with the specification's facts about the history. -/
structure Represents (a : Airport) (b : Board) (h : List Fact) : Prop where
  present : ∀ p pl, (b.status p).present.has pl = true ↔ Present h p pl
  radio : ∀ p, (b.status p).radio = true ↔ Radio h p
  trained : ∀ p, (b.status p).trained = true ↔ Trained h p
  located : ∀ p, (b.status p).located = true ↔ Located h p
  unresolved : ∀ p pl, (b.cell p pl).unresolved = true ↔ Unresolved a h p pl
  on : ∀ p pl i, (b.cell p pl).on.get i = true ↔ Effective a h p pl i
  contested : ∀ p pl i, (b.cell p pl).contested.get i = true ↔ Contested a h p pl i
  accompanied : ∀ p pl, (b.cell p pl).accompanied = true ↔ Accompanied h p pl
  complies : ∀ p pl, (b.cell p pl).complies = true ↔ pl = .movement ∧ Complies h p
  terms : ∀ p (P : Terms → Prop),
    ((b.cell p .movement).on.instruction = true ∧ P (b.cell p .movement).terms) ↔ Holds a h p P
  following : ∀ p pl, (b.cell p pl).following = true ↔ pl = .movement ∧ Following a h p
  foreign : ∀ p pl, (b.cell p pl).foreign = true ↔ pl = .movement ∧ Foreign a h p
  steady : ∀ p q, ((b.cell p .movement).on.instruction = true ∧
    (b.cell p .movement).terms.follows = true ∧ (b.cell p .movement).terms.leader = q ∧
    (b.cell p .movement).steady = true) ↔ Followed a h p q


theorem empty_represents (a : Airport) : Represents a Board.empty [] where
  present _ _ := iff_of_false (by intro x; cases ‹Place› <;> cases x) (since_nil _ _)
  radio _ := iff_of_false (fun x => nomatch x) (since_nil _ _)
  trained _ := iff_of_false (fun x => nomatch x) (since_nil _ _)
  located _ := iff_of_false (fun x => nomatch x) (since_nil _ _)
  unresolved _ _ := iff_of_false (fun x => nomatch x) fun ⟨newer, _, eq, _⟩ => by
    cases newer <;> cases eq
  on _ _ i := iff_of_false (by cases i <;> exact fun x => nomatch x) (latest_nil _ _ _)
  contested _ _ i := iff_of_false (by cases i <;> exact fun x => nomatch x) (recent_nil _ _)
  accompanied _ _ := iff_of_false (fun x => nomatch x) (since_nil _ _)
  complies _ _ := iff_of_false (fun x => nomatch x) fun x => since_nil _ _ x.2
  terms _ _ := iff_of_false (fun x => nomatch x.1) (latest_nil _ _ _)
  following _ _ := iff_of_false (fun x => nomatch x) fun x => latest_nil _ _ _ x.2
  foreign _ _ := iff_of_false (fun x => nomatch x) fun x => latest_nil _ _ _ x.2
  steady _ _ := iff_of_false (fun x => nomatch x.1) (latest_nil _ _ _)

/-! ## Findings and verdicts on a represented board -/

theorem inForce_iff (rep : Represents a b h) (p : Party) (pl : Place) (i : Item) :
    inForce (b.cell p pl) i = true ↔ InForce a h p pl i := by
  unfold inForce InForce
  rw [Bool.and_eq_true, Bool.not_eq_true', rep.on, ← rep.contested, Bool.not_eq_true]

theorem measured_iff (rep : Represents a b h) (p : Party) (pl : Place) :
    measured (b.cell p pl) = true ↔ Measured a h p pl := by
  unfold measured Measured
  rw [Bool.and_eq_true, inForce_iff rep, inForce_iff rep]

theorem controlled_iff (rep : Represents a b h) (p : Party) (pl : Place) (e : Escort)
    (view : p ≠ .escort → (e.radio = true ↔ Radio h .escort) ∧
      (e.here = true ↔ Present h .escort pl)) :
    controlled a p (b.cell p pl) (b.status p) e = true ↔ Controlled a h p pl := by
  unfold controlled Controlled Escorted
  cases a.tower
  · simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, rep.radio, inForce_iff rep]
  · simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, rep.radio, inForce_iff rep,
      measured_iff rep, rep.accompanied, bne_iff_ne, ne_eq]
    by_cases pe : p = .escort
    · simp [pe]
    · rw [(view pe).1, (view pe).2]
      simp [pe, and_assoc, or_assoc]

theorem instructed_iff (rep : Represents a b h) (p : Party) :
    instructed a p (b.cell p .movement) (b.status p) (b.disputed p .movement) = true ↔
      Instructed a h p := by
  unfold instructed Instructed
  have scope := rep.terms p (fun t => Present h p t.scope ∨ Present h p .movement)
  have e1 := inForce_iff rep p .movement .instruction
  have e2 : ((b.status p).present.has (b.cell p .movement).terms.scope ||
      (b.status p).present.movement) = true ↔
      Present h p (b.cell p .movement).terms.scope ∨ Present h p .movement := by
    rw [Bool.or_eq_true, rep.present]
    exact or_congr_right (rep.present p .movement)
  have e3 : (b.cell p .movement).on.instruction = true →
      ((!(b.cell p .movement).terms.follows ||
          ((b.cell p .movement).steady && !b.disputed p .movement)) = true ↔
        ∀ q, Holds a h p (fun t => t.follows = true ∧ t.leader = q) →
          Followed a h p q ∧ ¬ Contested a h q .movement .instruction) := by
    intro hon
    have dis : (b.disputed p .movement = true) ↔
        Contested a h (b.cell p .movement).terms.leader .movement .instruction :=
      rep.contested _ _ .instruction
    constructor
    · intro x q hq
      rw [← rep.terms] at hq
      obtain ⟨o, fl, lq⟩ := hq
      rw [fl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at x
      refine ⟨(rep.steady p q).mp ⟨o, fl, lq, x.1⟩, fun c => ?_⟩
      rw [← lq, ← dis, x.2] at c
      cases c
    · intro all
      cases fl : (b.cell p .movement).terms.follows
      · rfl
      · obtain ⟨fd, nc⟩ := all _ ((rep.terms p _).mp ⟨hon, fl, rfl⟩)
        obtain ⟨_, _, _, st⟩ := (rep.steady p _).mpr fd
        rw [← dis] at nc
        simp [st, nc]
  have e4 : (!a.checks.member p || inForce (b.cell p .movement) .positive) = true ↔
      (a.checks.member p = true → InForce a h p .movement .positive) := by
    rw [Bool.or_eq_true, inForce_iff rep]
    cases a.checks.member p <;> simp
  have e5 : (!a.checks.member p && inForce (b.cell p .movement) .agreement) = true ↔
      (a.checks.member p = false ∧ InForce a h p .movement .agreement) := by
    rw [Bool.and_eq_true, inForce_iff rep, Bool.not_eq_true']
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, e1, e2, e4, e5]
  constructor
  · rintro (⟨⟨⟨⟨hin, hnc⟩, hsc⟩, hfs⟩, hpos⟩ | x)
    · have hon : (b.cell p .movement).on.instruction = true := (rep.on p .movement _).mpr hin
      exact .inl ⟨scope.mp ⟨hon, hsc⟩, hnc, (e3 hon).mp hfs, hpos⟩
    · exact .inr x
  · rintro (⟨hs, hnc, hfs, hpos⟩ | x)
    · obtain ⟨hon, hsc⟩ := scope.mpr hs
      exact .inl ⟨⟨⟨⟨(rep.on p .movement _).mp hon, hnc⟩, hsc⟩, (e3 hon).mpr hfs⟩, hpos⟩
    · exact .inr x

theorem nonmovement_iff (a : Airport) (p : Party) (pl : Place) :
    nonmovement a p pl = true ↔ Local a p pl := by
  unfold nonmovement Local
  cases pl <;> simp

theorem regulated_iff (a : Airport) (p : Party) (pl : Place) :
    regulated a p pl = true ↔ Regulated a p pl := by
  unfold regulated Regulated
  cases pl <;> simp

theorem unknown_iff (a : Airport) (p : Party) (pl : Place) :
    unknown a p pl = true ↔
      (p.flies = true ∧ (pl = .safety ∨ (pl = .movement ∧ a.tower = false))) ∨
        (p.flies = false ∧ (pl = .movement ∨ pl = .safety) ∧ a.covered = false) := by
  unfold unknown
  cases p.flies <;> cases a.tower <;> cases a.covered <;> cases pl <;> simp

theorem uses_iff (rep : Represents a b h) (p : Party) (pl : Place) :
    uses a p pl (b.cell p pl) (b.status p) = true ↔ UsesEscort a h p pl := by
  unfold uses UsesEscort
  simp only [Bool.and_eq_true, regulated_iff, Bool.not_eq_true', ← Bool.not_eq_true, rep.radio,
    measured_iff rep, inForce_iff rep, bne_iff_ne, ne_eq, and_assoc]

/-- The findings of `findings` other than the escort's are the requirements of `Basic`. -/
theorem basic_get (rep : Represents a b h) (p : Party) (pl : Place) (e : Escort)
    (view : p ≠ .escort → (e.radio = true ↔ Radio h .escort) ∧
      (e.here = true ↔ Present h .escort pl))
    (k : Finding) (hk : k ≠ .escortAuthority ∧ k ≠ .escortTraining) :
    (findings a p pl (b.cell p pl) (b.status p) e (b.disputed p pl)).get k = true ↔
      Basic a h p pl k := by
  cases k <;> simp only [findings, Findings.get, Basic, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, nonmovement_iff, regulated_iff, inForce_iff rep, rep.trained,
    controlled_iff rep p pl e view]
  case instruction =>
    by_cases hm : pl = .movement
    · subst hm
      rw [instructed_iff rep]
      simp
    · simp [hm]
  case unknown =>
    by_cases hm : pl = .movement
    · subst hm
      have fi := instructed_iff rep p
      have fo : (b.cell p .movement).foreign = true ↔ Foreign a h p := by
        rw [rep.foreign]
        simp
      have fi' : instructed a p (b.cell p .movement) (b.status p) (b.disputed p .movement) =
          false ↔ ¬ Instructed a h p := by
        rw [← fi]
        simp
      rw [Bool.or_eq_true, unknown_iff, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', fi', fo]
      simp [or_assoc, and_assoc]
    · rw [Bool.or_eq_true, unknown_iff]
      simp [hm]
  all_goals simp_all

theorem ready_iff (f : Findings) :
    f.ready = true ↔ ∀ k, k ≠ .training → f.get k = false := by
  unfold Findings.ready
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ k nk
    cases k <;> first | exact absurd rfl nk | assumption
  · intro all
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨all .permission nofun, all .availability nofun⟩, all .readiness nofun⟩,
      all .instruction nofun⟩, all .procedures nofun⟩, all .necessity nofun⟩, all .control nofun⟩,
      all .escortAuthority nofun⟩, all .escortTraining nofun⟩, all .unknown nofun⟩

theorem clean_all (f : Findings) : f.clean = true ↔ ∀ k, f.get k = false := by
  unfold Findings.clean
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ k
    cases k <;> assumption
  · intro all
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨all .permission, all .availability⟩, all .readiness⟩, all .instruction⟩,
      all .procedures⟩, all .necessity⟩, all .training⟩, all .control⟩, all .escortAuthority⟩,
      all .escortTraining⟩, all .unknown⟩

/-- The escort's view at a place reports its own requirements other than training. -/
theorem escort_ready (rep : Represents a b h) (pl : Place) :
    (b.escort a pl).ready = true ↔ ∀ k, k ≠ .training → ¬ Basic a h .escort pl k := by
  unfold Board.escort escortAt
  rw [ready_iff]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  by_cases hk : k = .escortAuthority ∨ k = .escortTraining
  · rcases hk with rfl | rfl <;> simp [findings, Findings.get, uses, Basic]
  · rw [← Bool.not_eq_true, basic_get rep .escort pl _ (fun n => absurd rfl n) k
      ⟨fun x => hk (.inl x), fun x => hk (.inr x)⟩]

/-- Each finding of a proposal holds exactly when its requirement fails. -/
theorem decide_get (rep : Represents a b h) (p : Party) (pl : Place) (k : Finding) :
    (decide a b p pl).get k = true ↔ Missing a h p pl k := by
  have view : p ≠ .escort → ((b.escort a pl).radio = true ↔ Radio h .escort) ∧
      ((b.escort a pl).here = true ↔ Present h .escort pl) :=
    fun _ => ⟨rep.radio _, rep.present _ _⟩
  unfold decide
  cases k
  case escortAuthority =>
    simp only [findings, Findings.get, Missing, Bool.and_eq_true, Bool.not_eq_true',
      uses_iff rep]
    rw [← Bool.not_eq_true, escort_ready rep]
    simp only [Classical.not_forall, Classical.not_not, exists_prop]
  case escortTraining =>
    simp only [findings, Findings.get, Missing, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, uses_iff rep, Board.escort, escortAt, rep.trained]
  all_goals exact basic_get rep p pl _ view _ ⟨nofun, nofun⟩

/-- A proposal is clean exactly when the entry is authorized. -/
theorem decide_clean (rep : Represents a b h) (p : Party) (pl : Place) :
    (decide a b p pl).clean = true ↔ Authorized a h p pl := by
  rw [clean_all]
  exact forall_congr' fun k => by rw [← decide_get rep p pl k, Bool.not_eq_true]

theorem trusted_iff (rep : Represents a b h) (g : Grant) :
    trusted a g (b.status g.party).located = true ↔ Trusted a h g := by
  unfold trusted Trusted Issued
  cases hi : g.item <;> simp [rep.located, and_assoc, Decidable.imp_iff_not_or]

theorem leads_iff (rep : Represents a b h) (g : Grant) :
    leads g (b.status g.leader).present.movement (b.cell g.leader .movement) = true ↔
      Leads a h g := by
  unfold leads Leads
  have here : (b.status g.leader).present.movement = true ↔ Present h g.leader .movement :=
    rep.present _ .movement
  have direct : ((b.cell g.leader .movement).on.instruction = true ∧
      (b.cell g.leader .movement).terms.follows = false) ↔ Direct a h g.leader := by
    rw [direct_iff]
    exact rep.terms _ (fun t => t.follows = false)
  have cont : (b.cell g.leader .movement).contested.instruction = true ↔
      Contested a h g.leader .movement .instruction := rep.contested _ _ .instruction
  have comp : (b.cell g.leader .movement).complies = true ↔ Complies h g.leader := by
    rw [rep.complies]
    exact ⟨And.right, fun x => ⟨rfl, x⟩⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    here, cont, comp, ← direct]
  simp only [and_assoc]

theorem judge_grant (g : Grant) :
    b.judge a (Fact.grant g).act = verdict a g (b.status g.party).located
      (b.status g.leader).present.movement (b.cell g.leader .movement) := rfl

/-- The checker's test of a basis outside this model is `Outside`. -/
theorem outside_iff (rep : Represents a b h) (g : Grant) :
    (!g.leader.flies || (b.cell g.leader .movement).following ||
        (!(b.cell g.leader .movement).on.instruction &&
          inForce (b.cell g.leader .movement) .agreement)) = true ↔ Outside a h g := by
  unfold Outside
  have fo : (b.cell g.leader .movement).following = true ↔ Following a h g.leader := by
    rw [rep.following]
    simp
  have on : (b.cell g.leader .movement).on.instruction = true ↔
      Effective a h g.leader .movement .instruction := rep.on _ _ .instruction
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, fo, on,
    inForce_iff rep, or_assoc]

/-- A leader that this model accepts is never a basis outside it. -/
theorem leads_not_outside (g : Grant) : Leads a h g → ¬ Outside a h g := by
  rintro ⟨_, fl, _, _, d, _, _⟩ (nf | fo | ⟨ne, _⟩)
  · rw [fl] at nf
    cases nf
  · have both := latest_same (T := Trusted a) (fun _ _ x => x.1) (fun _ _ x => x.1)
      (fun _ g k t => .inr (.inr ⟨g, rfl, k, t⟩)) h d fo
    obtain ⟨_, _, _, _, _, ⟨⟨_, nf⟩, ⟨_, yf⟩⟩, _⟩ := both
    rw [nf] at yf
    cases yf
  · rw [direct_iff] at d
    obtain ⟨newer, g', older, eq, k, ⟨v, _⟩, live⟩ := d
    exact ne ⟨newer, g', older, eq, k, v, live⟩

theorem judge_untrusted (rep : Represents a b h) (g : Grant) :
    b.judge a (Fact.grant g).act = .untrusted ↔ ¬ Trusted a h g := by
  rw [judge_grant, ← trusted_iff rep]
  unfold verdict
  cases trusted a g (b.status g.party).located
  · simp
  · simp only [ite_true]
    split
    · split
      · simp
      · split <;> simp
    · simp

theorem judge_valid (rep : Represents a b h) (g : Grant) :
    b.judge a (Fact.grant g).act = .valid ↔ Valid a h g := by
  rw [judge_grant]
  unfold verdict Valid
  have ht := trusted_iff rep g
  have ho := outside_iff rep g
  have hl := leads_iff rep g
  by_cases t : Trusted a h g
  · rw [ite_eq_left (ht.mpr t)]
    by_cases fi : g.item = .instruction ∧ g.follows = true
    · have c : (g.item == .instruction && g.follows) = true := by simp [fi.1, fi.2]
      rw [ite_eq_left c]
      by_cases o : Outside a h g
      · rw [ite_eq_left (ho.mpr o)]
        refine iff_of_false (by decide) fun ⟨_, l⟩ => leads_not_outside g (l fi.1 fi.2) o
      · rw [ite_eq_right (fun x => o (ho.mp x))]
        by_cases l : Leads a h g
        · rw [ite_eq_left (hl.mpr l)]
          exact iff_of_true rfl ⟨t, fun _ _ => l⟩
        · rw [ite_eq_right (fun x => l (hl.mp x))]
          exact iff_of_false (by decide) fun ⟨_, l'⟩ => l (l' fi.1 fi.2)
    · have c : ¬ (g.item == .instruction && g.follows) = true := by
        intro x
        simp only [Bool.and_eq_true, beq_iff_eq] at x
        exact fi x
      rw [ite_eq_right c]
      exact iff_of_true rfl ⟨t, fun ii ff => absurd ⟨ii, ff⟩ fi⟩
  · rw [ite_eq_right (fun x => t (ht.mp x))]
    exact iff_of_false (by decide) fun x => t x.1

/-- The verdict `outside` marks exactly a trusted following instruction on a basis outside this
model. -/
theorem judge_outside (rep : Represents a b h) (g : Grant) :
    b.judge a (Fact.grant g).act = .outside ↔
      Trusted a h g ∧ g.item = .instruction ∧ g.follows = true ∧ Outside a h g := by
  rw [judge_grant]
  unfold verdict
  have ht := trusted_iff rep g
  have ho := outside_iff rep g
  by_cases t : Trusted a h g
  · rw [ite_eq_left (ht.mpr t)]
    by_cases fi : g.item = .instruction ∧ g.follows = true
    · have c : (g.item == .instruction && g.follows) = true := by simp [fi.1, fi.2]
      rw [ite_eq_left c]
      by_cases o : Outside a h g
      · rw [ite_eq_left (ho.mpr o)]
        exact iff_of_true rfl ⟨t, fi.1, fi.2, o⟩
      · rw [ite_eq_right (fun x => o (ho.mp x))]
        refine iff_of_false ?_ fun x => o x.2.2.2
        split <;> decide
    · have c : ¬ (g.item == .instruction && g.follows) = true := by
        intro x
        simp only [Bool.and_eq_true, beq_iff_eq] at x
        exact fi x
      rw [ite_eq_right c]
      exact iff_of_false (by decide) fun x => fi ⟨x.2.1, x.2.2.1⟩
  · rw [ite_eq_right (fun x => t (ht.mp x))]
    exact iff_of_false (by decide) fun x => t x.1

/-! ## One fact -/

theorem statusStep_present (p : Party) (s : Status) (x : Act) (pl : Place) :
    (statusStep p s x).present.has pl =
      if x.party = p ∧ x.place = pl ∧ x.kind = .enter then true
      else if x.party = p ∧ x.place = pl ∧ x.kind = .clear then false
      else s.present.has pl := by
  unfold statusStep
  by_cases e : x.party = p
  · simp only [e, true_and, ite_true]
    cases x.kind <;> by_cases r : x.place = pl <;> simp [Places.has_put, r, Eq.comm (a := pl)]
  · simp [e]

theorem statusStep_radio (p : Party) (s : Status) (x : Act) :
    (statusStep p s x).radio =
      if x.party = p ∧ x.kind = .radio then true
      else if x.party = p ∧ x.kind = .loseRadio then false else s.radio := by
  unfold statusStep
  by_cases e : x.party = p
  · simp only [e, true_and, ite_true]
    cases x.kind <;> simp
  · simp [e]

theorem statusStep_trained (p : Party) (s : Status) (x : Act) :
    (statusStep p s x).trained =
      if x.party = p ∧ x.kind = .trained then x.current else s.trained := by
  unfold statusStep
  by_cases e : x.party = p
  · simp only [e, true_and, ite_true]
    cases x.kind <;> simp
  · simp [e]

theorem statusStep_located (p : Party) (s : Status) (x : Act) :
    (statusStep p s x).located =
      if x.party = p ∧ x.kind = .locate then true
      else if x.party = p ∧ (x.kind = .enter ∨ x.kind = .clear) then false else s.located := by
  unfold statusStep
  by_cases e : x.party = p
  · simp only [e, true_and, ite_true]
    cases x.kind <;> simp
  · simp [e]

theorem cellStep_unresolved (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).unresolved =
      if x.kind = .enter ∧ x.party = p ∧ x.place = pl then (c.unresolved || (!here && !clean))
      else if x.kind = .clear ∧ x.party = p ∧ x.place = pl then false
      else c.unresolved := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_on (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool) (x : Act)
    (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).on =
      if x.kind = .clear ∧ x.party = p ∧ x.place = pl then c.on.keep a
      else if x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl then
        (if v = .untrusted then c.on else c.on.mark x.grant.item (v == .valid))
      else if x.kind = .revoke ∧ x.party = p ∧ x.place = pl then c.on.mark x.item false
      else c.on := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_contested (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).contested =
      if x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl then
        c.contested.mark x.grant.item (v == .untrusted)
      else if x.kind = .resolve ∧ x.party = p ∧ x.place = pl then c.contested.mark x.item false
      else if x.kind = .dispute ∧ x.party = p ∧ x.place = pl then c.contested.mark x.item true
      else c.contested := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_accompanied (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).accompanied =
      if x.kind = .accompany ∧ x.party = p ∧ x.place = pl then true
      else if (x.kind = .clear ∧ x.place = pl ∧ (x.party = p ∨ x.party = .escort)) ∨
          (x.kind = .enter ∧ x.party = .escort ∧ x.place = pl) ∨
          (x.kind = .loseEscort ∧ x.party = p) then false
      else c.accompanied := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_complies (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).complies =
      if x.kind = .compliance ∧ x.party = p ∧ pl = .movement then x.current
      else if (x.kind = .enter ∧ x.party = p ∧ x.place = .movement ∧ pl = .movement) ∨
          (x.kind = .clear ∧ x.party = p ∧ x.place = pl ∧ pl = .movement) ∨
          (x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl ∧
            x.grant.item = .instruction ∧ pl = .movement) ∨
          (x.kind = .revoke ∧ x.party = p ∧ x.place = pl ∧ x.item = .instruction ∧
            pl = .movement) then false
      else c.complies := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_terms (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).terms =
      if x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl ∧
          x.grant.item = .instruction ∧ v = .valid then x.grant.terms
      else c.terms := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_steady (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).steady =
      if x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl ∧
          x.grant.item = .instruction ∧ v = .valid then true
      else if (x.kind = .clear ∧ x.place = .movement ∧ pl = .movement ∧
            c.terms.leader = x.party) ∨
          (x.kind = .grant ∧ x.grant.item = .instruction ∧ x.grant.place = .movement ∧
            pl = .movement ∧ c.terms.leader = x.grant.party ∧
            (v = .outside ∨ v = .refused ∨ v = .valid)) ∨
          (x.kind = .revoke ∧ x.item = .instruction ∧ x.place = .movement ∧ pl = .movement ∧
            c.terms.leader = x.party) then false
      else c.steady := by
  unfold cellStep
  cases x.kind <;> simp


theorem cellStep_following (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).following =
      if x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl ∧
          x.grant.item = .instruction then
        (if v = .untrusted then c.following else x.grant.follows)
      else if (x.kind = .clear ∧ x.party = p ∧ x.place = pl) ∨
          (x.kind = .revoke ∧ x.party = p ∧ x.place = pl ∧ x.item = .instruction) then false
      else c.following := by
  unfold cellStep
  cases x.kind <;> simp

theorem cellStep_foreign (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (x : Act) (v : Verdict) (clean : Bool) :
    (cellStep a p pl c here x v clean).foreign =
      if x.kind = .grant ∧ x.grant.party = p ∧ x.grant.place = pl ∧
          x.grant.item = .instruction then
        (if v = .untrusted then c.foreign else v == .outside)
      else if (x.kind = .clear ∧ x.party = p ∧ x.place = pl) ∨
          (x.kind = .revoke ∧ x.party = p ∧ x.place = pl ∧ x.item = .instruction) then false
      else c.foreign := by
  unfold cellStep
  cases x.kind <;> simp

theorem step_cell (a : Airport) (b : Board) (f : Fact) (p : Party) (pl : Place) :
    (step a b f).cell p pl = cellStep a p pl (b.cell p pl) ((b.status p).present.has pl) f.act
      (b.judge a f.act) (b.entered a f.act) := rfl

theorem step_status (a : Airport) (b : Board) (f : Fact) (p : Party) :
    (step a b f).status p = statusStep p (b.status p) f.act := rfl

theorem judge_cases (rep : Represents a b h) (g : Grant) :
    (b.judge a (Fact.grant g).act = .untrusted ∧ ¬ Trusted a h g ∧ ¬ Valid a h g) ∨
      (b.judge a (Fact.grant g).act = .outside ∧ Trusted a h g ∧ ¬ Valid a h g) ∨
      (b.judge a (Fact.grant g).act = .refused ∧ Trusted a h g ∧ ¬ Valid a h g) ∨
      (b.judge a (Fact.grant g).act = .valid ∧ Trusted a h g ∧ Valid a h g) := by
  have u := judge_untrusted rep g
  have v := judge_valid rep g
  have tv : ∀ w, b.judge a (Fact.grant g).act = w → w ≠ .untrusted → w ≠ .valid →
      Trusted a h g ∧ ¬ Valid a h g := fun w hw nu nv =>
    ⟨Classical.byContradiction fun nt => nu (hw ▸ u.mpr nt), fun x => nv (hw ▸ v.mpr x)⟩
  cases hv : b.judge a (Fact.grant g).act
  · have nt := u.mp hv
    exact .inl ⟨rfl, nt, fun x => nt x.1⟩
  · exact .inr (.inl ⟨rfl, tv _ hv nofun nofun⟩)
  · exact .inr (.inr (.inl ⟨rfl, tv _ hv nofun nofun⟩))
  · have vv := v.mp hv
    exact .inr (.inr (.inr ⟨rfl, vv.1, vv⟩))

theorem judge_other (hf : ∀ g, f ≠ .grant g) : b.judge a f.act = .untrusted := by
  cases f <;> first | exact absurd rfl (hf _) | rfl

theorem entered_enter (a : Airport) (b : Board) (q : Party) (r : Place) :
    b.entered a (Fact.enter q r).act = (decide a b q r).clean := rfl

theorem present_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) :
    ((step a b f).status p).present.has pl = true ↔ Present (f :: h) p pl := by
  rw [present_cons, ← rep.present, step_status, statusStep_present]
  cases f <;> simp [Fact.act] <;> simp [Decidable.imp_iff_not_or]

theorem radio_step (rep : Represents a b h) (f : Fact) (p : Party) :
    ((step a b f).status p).radio = true ↔ Radio (f :: h) p := by
  rw [radio_cons, ← rep.radio, step_status, statusStep_radio]
  cases f <;> simp [Fact.act] <;> simp [Decidable.imp_iff_not_or]

theorem trained_step (rep : Represents a b h) (f : Fact) (p : Party) :
    ((step a b f).status p).trained = true ↔ Trained (f :: h) p := by
  rw [trained_cons, ← rep.trained, step_status, statusStep_trained]
  cases f <;> simp [Fact.act]
  case trained q v =>
    by_cases e : q = p
    · subst e
      cases v <;> simp
    · simp [e]

theorem located_step (rep : Represents a b h) (f : Fact) (p : Party) :
    ((step a b f).status p).located = true ↔ Located (f :: h) p := by
  rw [located_cons, ← rep.located, step_status, statusStep_located]
  cases f <;> simp [Fact.act, Moves] <;> simp [Decidable.imp_iff_not_or]

theorem unresolved_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) :
    ((step a b f).cell p pl).unresolved = true ↔ Unresolved a (f :: h) p pl := by
  rw [unresolved_cons, ← rep.unresolved, step_cell, cellStep_unresolved]
  cases f
  case enter q r =>
    rw [entered_enter]
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        rw [← rep.present, ← decide_clean rep]
        cases (b.cell q r).unresolved <;> cases (b.status q).present.has r <;>
          cases (decide a b q r).clean <;> simp [Fact.act]
      · simp [Fact.act, e2]
    · simp [Fact.act, e1]
  case clear q r =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        simp [Fact.act]
      · simp [Fact.act, e2]
    · simp [Fact.act, e1]
  all_goals simp [Fact.act]

theorem on_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) (i : Item) :
    ((step a b f).cell p pl).on.get i = true ↔ Effective a (f :: h) p pl i := by
  rw [effective_cons, ← rep.on, step_cell, cellStep_on]
  cases f
  case grant g =>
    have jc := judge_cases rep g
    obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
    by_cases e1 : gp = p
    · subst e1
      by_cases e2 : gpl = pl
      · subst e2
        by_cases e3 : gi = i
        · subst e3
          rcases jc with ⟨hv, nt, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, vv⟩ <;> rw [hv] <;>
            simp_all [Fact.act, Ends, Key, Items.get_mark]
        · have e3' : i ≠ gi := fun x => e3 x.symm
          rcases jc with ⟨hv, nt, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, vv⟩ <;> rw [hv] <;>
            simp [Fact.act, Ends, Key, Items.get_mark, e3, e3']
      · simp [Fact.act, Ends, Key, e2]
    · simp [Fact.act, Ends, Key, e1]
  case clear q r =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        simp [Fact.act, Ends, Items.get_keep]
      · simp [Fact.act, Ends, e2]
    · simp [Fact.act, Ends, e1]
  case revoke q r j =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        by_cases ij : j = i
        · subst ij
          simp [Fact.act, Ends, Items.get_mark]
        · simp [Fact.act, Ends, Items.get_mark, Ne.symm ij, ij]
      · simp [Fact.act, Ends, e2]
    · simp [Fact.act, Ends, e1]
  all_goals simp [Fact.act, Ends]

theorem contested_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) (i : Item) :
    ((step a b f).cell p pl).contested.get i = true ↔ Contested a (f :: h) p pl i := by
  rw [contested_cons, ← rep.contested, step_cell, cellStep_contested]
  cases f
  case grant g =>
    have jc := judge_cases rep g
    obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
    by_cases e1 : gp = p
    · subst e1
      by_cases e2 : gpl = pl
      · subst e2
        by_cases e3 : gi = i
        · subst e3
          rcases jc with ⟨hv, nt, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, vv⟩ <;> rw [hv] <;>
            simp_all [Fact.act, Key, Items.get_mark]
        · have e3' : i ≠ gi := fun x => e3 x.symm
          simp [Fact.act, Key, Items.get_mark, e3, e3']
      · simp [Fact.act, Key, e2]
    · simp [Fact.act, Key, e1]
  case resolve q r j =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        by_cases ij : j = i
        · subst ij
          simp [Fact.act, Items.get_mark]
        · simp [Fact.act, Items.get_mark, Ne.symm ij, ij]
      · simp [Fact.act, e2]
    · simp [Fact.act, e1]
  case dispute q r j =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        by_cases ij : j = i
        · subst ij
          simp [Fact.act, Items.get_mark]
        · simp [Fact.act, Items.get_mark, Ne.symm ij, ij]
      · simp [Fact.act, e2]
    · simp [Fact.act, e1]
  all_goals simp [Fact.act]


theorem accompanied_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) :
    ((step a b f).cell p pl).accompanied = true ↔ Accompanied (f :: h) p pl := by
  rw [accompanied_cons, ← rep.accompanied, step_cell, cellStep_accompanied]
  cases f
  case accompany q r =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = pl
      · subst e2
        simp [Fact.act]
      · simp [Fact.act, e2]
    · simp [Fact.act, e1]
  case clear q r =>
    by_cases e2 : r = pl
    · subst e2
      by_cases e1 : q = p
      · subst e1
        simp [Fact.act]
      · by_cases e3 : q = .escort
        · subst e3
          simp [Fact.act]
        · simp [Fact.act, e1, e3]
    · simp [Fact.act, e2]
  case loseEscort q =>
    by_cases e1 : q = p
    · subst e1
      simp [Fact.act]
    · simp [Fact.act, e1]
  all_goals simp [Fact.act] <;> simp [Decidable.imp_iff_not_or]

theorem complies_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) :
    ((step a b f).cell p pl).complies = true ↔ pl = .movement ∧ Complies (f :: h) p := by
  rw [step_cell, cellStep_complies]
  by_cases m : pl = .movement
  · subst m
    rw [complies_cons]
    have c := rep.complies p .movement
    simp only [true_and] at c ⊢
    rw [← c]
    cases f
    case compliance q v =>
      by_cases e1 : q = p
      · subst e1
        cases v <;> simp [Fact.act]
      · simp [Fact.act, e1]
    case clear q r =>
      by_cases e1 : q = p
      · subst e1
        by_cases e2 : r = .movement
        · subst e2
          simp [Fact.act]
        · simp [Fact.act, e2]
      · simp [Fact.act, e1]
    case revoke q r j =>
      by_cases e1 : q = p
      · subst e1
        by_cases e2 : r = .movement
        · subst e2
          by_cases e3 : j = .instruction
          · subst e3
            simp [Fact.act]
          · simp [Fact.act, e3]
        · simp [Fact.act, e2]
      · simp [Fact.act, e1]
    case grant g =>
      obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
      simp only [Fact.act, Key]
      by_cases e1 : gp = p
      · subst e1
        by_cases e2 : gpl = .movement
        · subst e2
          by_cases e3 : gi = .instruction
          · subst e3
            simp
          · simp [e3]
        · simp [e2]
      · simp [e1]
    all_goals simp [Fact.act] <;> simp [Decidable.imp_iff_not_or]
  · have c := rep.complies p pl
    simp only [m, false_and, iff_false] at c ⊢
    cases f <;> simp [Fact.act, c]

theorem Items.get_instruction (s : Items) : s.get .instruction = s.instruction := rfl

theorem terms_step (rep : Represents a b h) (f : Fact) (p : Party) (P : Terms → Prop) :
    (((step a b f).cell p .movement).on.instruction = true ∧
      P ((step a b f).cell p .movement).terms) ↔ Holds a (f :: h) p P := by
  rw [holds_cons, ← rep.terms, step_cell]
  simp only [← Items.get_instruction]
  rw [cellStep_on, cellStep_terms]
  cases f
  case grant g =>
    have jc := judge_cases rep g
    obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
    by_cases e1 : gp = p
    · subst e1
      by_cases e2 : gpl = .movement
      · subst e2
        by_cases e3 : gi = .instruction
        · subst e3
          rcases jc with ⟨hv, nt, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, vv⟩ <;> rw [hv] <;>
            simp_all [Fact.act, Ends, Key, Items.get_mark, Grant.terms]
        · have e3' : Item.instruction ≠ gi := fun x => e3 x.symm
          rcases jc with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv] <;>
            simp [Fact.act, Ends, Key, Items.get_mark, e3, e3']
      · simp [Fact.act, Ends, Key, e2]
    · simp [Fact.act, Ends, Key, e1]
  case clear q r =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = .movement
      · subst e2
        simp [Fact.act, Ends, Items.get_keep, Airport.lasts]
      · simp [Fact.act, Ends, e2]
    · simp [Fact.act, Ends, e1]
  case revoke q r j =>
    by_cases e1 : q = p
    · subst e1
      by_cases e2 : r = .movement
      · subst e2
        by_cases ij : j = .instruction
        · subst ij
          simp [Fact.act, Ends, Items.get_mark]
        · simp [Fact.act, Ends, Items.get_mark, Ne.symm ij, ij]
      · simp [Fact.act, Ends, e2]
    · simp [Fact.act, Ends, e1]
  all_goals simp [Fact.act, Ends]


theorem steady_step (rep : Represents a b h) (f : Fact) (p q : Party) :
    (((step a b f).cell p .movement).on.instruction = true ∧
      ((step a b f).cell p .movement).terms.follows = true ∧
      ((step a b f).cell p .movement).terms.leader = q ∧
      ((step a b f).cell p .movement).steady = true) ↔ Followed a (f :: h) p q := by
  rw [followed_cons, ← rep.steady, step_cell]
  simp only [← Items.get_instruction]
  rw [cellStep_on, cellStep_terms, cellStep_steady]
  cases f
  case grant g =>
    have jc := judge_cases rep g
    obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
    by_cases e2 : gpl = .movement
    · subst e2
      by_cases e3 : gi = .instruction
      · subst e3
        by_cases e1 : gp = p
        · subst e1
          rcases jc with ⟨hv, nt, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, vv⟩ <;> rw [hv] <;>
            simp_all [Fact.act, Ends, Key, Items.get_mark, Grant.terms]
        · rcases jc with ⟨hv, nt, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, nv⟩ | ⟨hv, t, vv⟩ <;> rw [hv] <;>
            by_cases lq : (b.cell p .movement).terms.leader = q <;>
            by_cases gq : q = gp <;> simp_all [Fact.act, Ends, Key] <;> intros <;>
            exact fun x => gq x.symm
      · have e3' : Item.instruction ≠ gi := fun x => e3 x.symm
        rcases jc with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv] <;>
          by_cases e1 : gp = p <;> simp [Fact.act, Ends, Key, Items.get_mark, e3, e3', e1]
    · rcases jc with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv] <;>
        simp [Fact.act, Ends, Key, e2]
  case clear r pl =>
    by_cases e2 : pl = .movement
    · subst e2
      by_cases e1 : r = p
      · subst e1
        simp [Fact.act, Ends, Items.get_keep, Airport.lasts]
      · by_cases lq : (b.cell p .movement).terms.leader = q <;>
          by_cases rq : q = r <;> simp_all [Fact.act, Ends, Airport.lasts] <;> intros <;>
          exact fun x => rq x.symm
    · simp [Fact.act, Ends, e2]
  case revoke r pl j =>
    by_cases e2 : pl = .movement
    · subst e2
      by_cases ij : j = .instruction
      · subst ij
        by_cases e1 : r = p
        · subst e1
          simp [Fact.act, Ends, Items.get_mark]
        · by_cases lq : (b.cell p .movement).terms.leader = q <;>
            by_cases rq : q = r <;> simp_all [Fact.act, Ends] <;> intros <;>
            exact fun x => rq x.symm
      · by_cases e1 : r = p <;> simp [Fact.act, Ends, Items.get_mark, Ne.symm ij, ij, e1]
    · simp [Fact.act, Ends, e2]
  all_goals simp [Fact.act, Ends]

theorem following_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) :
    ((step a b f).cell p pl).following = true ↔ pl = .movement ∧ Following a (f :: h) p := by
  rw [step_cell, cellStep_following]
  by_cases m : pl = .movement
  · subst m
    rw [following_cons]
    have c := rep.following p .movement
    simp only [true_and] at c ⊢
    rw [← c]
    cases f
    case grant g =>
      have jc := judge_cases rep g
      obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
      by_cases e : gp = p ∧ gpl = .movement ∧ gi = .instruction
      · obtain ⟨rfl, rfl, rfl⟩ := e
        rcases jc with ⟨hv, nt, _⟩ | ⟨hv, t, _⟩ | ⟨hv, t, _⟩ | ⟨hv, t, _⟩ <;> rw [hv] <;>
          simp_all [Fact.act, Ends, Key]
      · simp only [not_and] at e
        simp only [Fact.act, Key, true_and]
        by_cases e1 : gp = p
        · subst e1
          by_cases e2 : gpl = .movement
          · subst e2
            simp [Ends, Key, e rfl rfl]
          · simp [Ends, Key, e2]
        · simp [Ends, Key, e1]
    case clear q r =>
      by_cases e1 : q = p
      · subst e1
        by_cases e2 : r = .movement
        · subst e2
          simp [Fact.act, Ends, Airport.lasts]
        · simp [Fact.act, Ends, e2]
      · simp [Fact.act, Ends, e1]
    case revoke q r j =>
      by_cases e1 : q = p
      · subst e1
        by_cases e2 : r = .movement
        · subst e2
          by_cases ij : j = .instruction
          · subst ij
            simp [Fact.act, Ends]
          · simp [Fact.act, Ends, ij]
        · simp [Fact.act, Ends, e2]
      · simp [Fact.act, Ends, e1]
    all_goals simp [Fact.act, Ends]
  · have c := rep.following p pl
    simp only [m, false_and, iff_false] at c ⊢
    cases f
    case grant g =>
      have jc := judge_cases rep g
      obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
      by_cases e : gp = p ∧ gpl = pl ∧ gi = .instruction
      · obtain ⟨rfl, rfl, rfl⟩ := e
        have nt : ¬ Trusted a h ⟨gp, gpl, .instruction, src, med, cond, fol, lead, dist, pro,
            hol, sc⟩ := fun t => m t.1
        rcases jc with ⟨hv, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩
        · rw [hv]
          simp [Fact.act, c]
        all_goals exact absurd t nt
      · simp only [not_and] at e
        simp only [Fact.act]
        by_cases e1 : gp = p
        · subst e1
          by_cases e2 : gpl = pl
          · subst e2
            simp [c, e rfl rfl]
          · simp [c, e2]
        · simp [c, e1]
    all_goals simp [Fact.act, c]

theorem foreign_step (rep : Represents a b h) (f : Fact) (p : Party) (pl : Place) :
    ((step a b f).cell p pl).foreign = true ↔ pl = .movement ∧ Foreign a (f :: h) p := by
  rw [step_cell, cellStep_foreign]
  by_cases m : pl = .movement
  · subst m
    rw [foreign_cons]
    have c := rep.foreign p .movement
    simp only [true_and] at c ⊢
    rw [← c]
    cases f
    case grant g =>
      have jc := judge_cases rep g
      have jo := judge_outside rep g
      obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
      by_cases e : gp = p ∧ gpl = .movement ∧ gi = .instruction
      · obtain ⟨rfl, rfl, rfl⟩ := e
        rcases jc with ⟨hv, nt, _⟩ | ⟨hv, t, _⟩ | ⟨hv, t, _⟩ | ⟨hv, t, _⟩
        · rw [hv]
          simp [Fact.act, Ends, Key, nt]
        · rw [hv]
          have o := jo.mp hv
          exact iff_of_true (by simp [Fact.act])
            (.inl ⟨_, rfl, ⟨rfl, rfl, rfl⟩, t, o.2.2.1, o.2.2.2⟩)
        · rw [hv]
          have no : ¬ (fol = true ∧ Outside a h ⟨gp, .movement, .instruction, src, med, cond,
              fol, lead, dist, pro, hol, sc⟩) := fun x => by
            rw [jo.mpr ⟨t, rfl, x⟩] at hv
            cases hv
          refine iff_of_false (by simp [Fact.act]) ?_
          rintro (⟨g', e, _, _, fo, co⟩ | ⟨_, n⟩)
          · cases e
            exact no ⟨fo, co⟩
          · exact n (.inr (.inr ⟨_, rfl, ⟨rfl, rfl, rfl⟩, t⟩))
        · rw [hv]
          have no : ¬ (fol = true ∧ Outside a h ⟨gp, .movement, .instruction, src, med, cond,
              fol, lead, dist, pro, hol, sc⟩) := fun x => by
            rw [jo.mpr ⟨t, rfl, x⟩] at hv
            cases hv
          refine iff_of_false (by simp [Fact.act]) ?_
          rintro (⟨g', e, _, _, fo, co⟩ | ⟨_, n⟩)
          · cases e
            exact no ⟨fo, co⟩
          · exact n (.inr (.inr ⟨_, rfl, ⟨rfl, rfl, rfl⟩, t⟩))
      · have e' : ¬ (gp = p ∧ gpl = .movement ∧ gi = .instruction) := e
        simp only [Fact.act, Key, true_and]
        simp only [not_and] at e'
        by_cases e1 : gp = p
        · subst e1
          by_cases e2 : gpl = .movement
          · subst e2
            simp [Ends, Key, e' rfl rfl]
          · simp [Ends, Key, e2]
        · simp [Ends, Key, e1]
    case clear q r =>
      by_cases e1 : q = p
      · subst e1
        by_cases e2 : r = .movement
        · subst e2
          simp [Fact.act, Ends, Airport.lasts]
        · simp [Fact.act, Ends, e2]
      · simp [Fact.act, Ends, e1]
    case revoke q r j =>
      by_cases e1 : q = p
      · subst e1
        by_cases e2 : r = .movement
        · subst e2
          by_cases ij : j = .instruction
          · subst ij
            simp [Fact.act, Ends]
          · simp [Fact.act, Ends, ij]
        · simp [Fact.act, Ends, e2]
      · simp [Fact.act, Ends, e1]
    all_goals simp [Fact.act, Ends]
  · have c := rep.foreign p pl
    simp only [m, false_and, iff_false] at c ⊢
    cases f
    case grant g =>
      have jc := judge_cases rep g
      obtain ⟨gp, gpl, gi, src, med, cond, fol, lead, dist, pro, hol, sc⟩ := g
      by_cases e : gp = p ∧ gpl = pl ∧ gi = .instruction
      · obtain ⟨rfl, rfl, rfl⟩ := e
        have nt : ¬ Trusted a h ⟨gp, gpl, .instruction, src, med, cond, fol, lead, dist, pro,
            hol, sc⟩ := fun t => m t.1
        rcases jc with ⟨hv, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩
        · rw [hv]
          simp [Fact.act, c]
        all_goals exact absurd t nt
      · simp only [not_and] at e
        simp only [Fact.act]
        by_cases e1 : gp = p
        · subst e1
          by_cases e2 : gpl = pl
          · subst e2
            simp [c, e rfl rfl]
          · simp [c, e2]
        · simp [c, e1]
    all_goals simp [Fact.act, c]

theorem Represents.step (rep : Represents a b h) (f : Fact) :
    Represents a (step a b f) (f :: h) where
  present := present_step rep f
  radio := radio_step rep f
  trained := trained_step rep f
  located := located_step rep f
  unresolved := unresolved_step rep f
  on := on_step rep f
  contested := contested_step rep f
  accompanied := accompanied_step rep f
  complies := complies_step rep f
  following := following_step rep f
  foreign := foreign_step rep f
  terms := terms_step rep f
  steady := steady_step rep f

/-- The board after any history represents it. -/
theorem run_represents (a : Airport) : ∀ h : List Fact, Represents a (run a h) h
  | [] => empty_represents a
  | f :: h => (run_represents a h).step f

theorem following_requires_renewed_evidence (a : Airport) (older newer : List Fact)
    (g : Grant) (item : g.item = .instruction) (follow : g.follows = true)
    (missing : Fact.compliance g.leader true ∉ newer) :
    (run a (newer ++ .compliance g.leader false :: older)).judge a (Fact.grant g).act ≠ .valid := by
  intro ok
  have lead := ((judge_valid (run_represents a _) g).mp ok).2 item follow
  have current : Complies (newer ++ .compliance g.leader false :: older) g.leader := by
    exact lead.2.2.2.2.2.2
  clear ok lead
  induction newer with
  | nil => simp [complies_cons] at current
  | cons f fs ih =>
    rw [List.cons_append, complies_cons] at current
    rcases current with h | h
    · exact missing (List.mem_cons.mpr (.inl h.symm))
    · exact ih (fun h => missing (List.mem_cons_of_mem _ h)) h.2

/-- Each finding of a proposal after a history holds exactly when its requirement fails. -/
theorem decide_iff (a : Airport) (h : List Fact) (p : Party) (pl : Place) (k : Finding) :
    (decide a (run a h) p pl).get k = true ↔ Missing a h p pl k :=
  decide_get (run_represents a h) p pl k

/-- A proposal after a history is clean exactly when the entry is authorized. -/
theorem clean_iff (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    (decide a (run a h) p pl).clean = true ↔ Authorized a h p pl :=
  decide_clean (run_represents a h) p pl


/-- The board's `lapsed` reports exactly the parties in a place without the evidence that their
entry would need now. -/
theorem lapsed_iff (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    lapsed a (run a h) p pl = true ↔ Lapsed a h p pl := by
  unfold lapsed Lapsed
  rw [Bool.and_eq_true, (run_represents a h).present, Bool.not_eq_true', ← Bool.not_eq_true,
    clean_iff]

/-! ## Guarantees of the specification -/

/-- An observed entry is recorded whether or not its evidence was complete. -/
theorem entry_present (h : List Fact) (p : Party) (pl : Place) :
    Present (.enter p pl :: h) p pl :=
  (present_cons _ h p pl).mpr (.inl rfl)

/-- An entry of an absent party without the evidence that it needs is unresolved. -/
theorem entry_unresolved (out : ¬ Present h p pl) (un : ¬ Authorized a h p pl) :
    Unresolved a (.enter p pl :: h) p pl :=
  (unresolved_cons a _ h p pl).mpr (.inl ⟨rfl, out, un⟩)

/-- A party stays present until it is observed clear, whatever else happens. -/
theorem present_until_clear (hp : Present h p pl) :
    ∀ {newer : List Fact}, (∀ f ∈ newer, f ≠ .clear p pl) → Present (newer ++ h) p pl
  | [], _ => hp
  | f :: _, absent => (present_cons f _ p pl).mpr
      (.inr ⟨absent f (.head _), present_until_clear hp fun x m => absent x (.tail _ m)⟩)

/-- An unresolved entry stays unresolved until the party is observed clear: no later grant,
resolution, or other fact resolves the earlier entry. -/
theorem unresolved_until_clear (hu : Unresolved a h p pl) :
    ∀ {newer : List Fact}, (∀ f ∈ newer, f ≠ .clear p pl) → Unresolved a (newer ++ h) p pl
  | [], _ => hu
  | f :: _, absent => (unresolved_cons a f _ p pl).mpr
      (.inr ⟨absent f (.head _), unresolved_until_clear hu fun x m => absent x (.tail _ m)⟩)

/-- An observation of a party where it already is records no new entry. -/
theorem reobserved (here : Present h p pl) :
    Unresolved a (.enter p pl :: h) p pl ↔ Unresolved a h p pl := by
  rw [unresolved_cons]
  constructor
  · rintro (⟨_, out, _⟩ | ⟨_, x⟩)
    · exact absurd here out
    · exact x
  · exact fun x => .inr ⟨fun e => Fact.noConfusion e, x⟩

/-- An observed clear ends the party's presence there, its unresolved entry, its accompaniment,
and every item that the airport does not let last beyond an exit, a movement instruction among
them. -/
theorem exit_resets (a : Airport) (h : List Fact) (p : Party) (pl : Place) (i : Item)
    (one : a.lasts i = false) :
    ¬ Present (.clear p pl :: h) p pl ∧ ¬ Unresolved a (.clear p pl :: h) p pl ∧
      ¬ Accompanied (.clear p pl :: h) p pl ∧ ¬ Effective a (.clear p pl :: h) p pl i := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases (present_cons _ h p pl).mp x with e | ⟨ne, _⟩
    · cases e
    · exact ne rfl
  · rcases (unresolved_cons a _ h p pl).mp x with ⟨e, _⟩ | ⟨ne, _⟩
    · cases e
    · exact ne rfl
  · rcases (accompanied_cons _ h p pl).mp x with e | ⟨ne, _⟩
    · cases e
    · exact ne (.inr (.inl rfl))
  · rcases (effective_cons a _ h p pl i).mp x with ⟨g, e, _⟩ | ⟨_, ne⟩
    · cases e
    · exact ne (.inr (.inl ⟨rfl, one⟩))

/-- A host-verified withdrawal ends the item, whoever withdrew. -/
theorem revoke_ends (a : Airport) (h : List Fact) (p : Party) (pl : Place) (i : Item) :
    ¬ Effective a (.revoke p pl i :: h) p pl i := by
  intro x
  rcases (effective_cons a _ h p pl i).mp x with ⟨g, e, _⟩ | ⟨_, ne⟩
  · cases e
  · exact ne (.inl rfl)

/-- The loss of radio ends the radio, and the loss of accompaniment ends every accompaniment of
the party. -/
theorem loss_ends (h : List Fact) (p : Party) (pl : Place) :
    ¬ Radio (.loseRadio p :: h) p ∧ ¬ Accompanied (.loseEscort p :: h) p pl := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rcases (radio_cons _ h p).mp x with e | ⟨ne, _⟩
    · cases e
    · exact ne rfl
  · rcases (accompanied_cons _ h p pl).mp x with e | ⟨ne, _⟩
    · cases e
    · exact ne (.inl rfl)

/-- After the escort is observed clear of a place, a party there is accompanied only after a fresh
report of accompaniment: the escort's return alone restores nothing. -/
theorem accompaniment_after_clear (h : List Fact) (p : Party) (pl : Place) :
    ∀ newer : List Fact, Accompanied (newer ++ .clear .escort pl :: h) p pl →
      Fact.accompany p pl ∈ newer
  | [], x => by
    rcases (accompanied_cons _ h p pl).mp x with e | ⟨ne, _⟩
    · cases e
    · exact absurd (.inr (.inr (.inl rfl))) ne
  | f :: newer, x => by
    rcases (accompanied_cons f _ p pl).mp x with e | ⟨_, rest⟩
    · exact e ▸ .head _
    · exact .tail _ (accompaniment_after_clear h p pl newer rest)

/-- A grant that is not trusted neither establishes nor ends its item, and it disputes the item
until a host-verified resolution or a trusted grant. -/
theorem untrusted_grant (g : Grant) (untrusted : ¬ Trusted a h g) (k : Key p pl i g) :
    (Effective a (.grant g :: h) p pl i ↔ Effective a h p pl i) ∧
      Contested a (.grant g :: h) p pl i ∧ ¬ InForce a (.grant g :: h) p pl i := by
  have eff : Effective a (.grant g :: h) p pl i ↔ Effective a h p pl i := by
    rw [effective_cons]
    constructor
    · rintro (⟨g', e, _, v⟩ | ⟨x, _⟩)
      · cases e
        exact absurd v.1 untrusted
      · exact x
    · intro x
      refine .inr ⟨x, ?_⟩
      rintro (e | ⟨e, _⟩ | ⟨g', e, _, t⟩)
      · cases e
      · cases e
      · cases e
        exact untrusted t
  have con : Contested a (.grant g :: h) p pl i := (contested_cons a _ h p pl i).mpr
    (.inl (.inr ⟨g, rfl, k, untrusted⟩))
  exact ⟨eff, con, fun x => x.2 con⟩

/-- An unverified claim against an item neither ends that item nor any other, keeps every
presence, and puts the item in dispute. -/
theorem dispute_keeps (a : Airport) (h : List Fact) (p : Party) (pl : Place) (i : Item) :
    (∀ q r j, Effective a (.dispute p pl i :: h) q r j ↔ Effective a h q r j) ∧
      (∀ q r, Present (.dispute p pl i :: h) q r ↔ Present h q r) ∧
      Contested a (.dispute p pl i :: h) p pl i := by
  refine ⟨fun q r j => ?_, fun q r => ?_, (contested_cons a _ h p pl i).mpr (.inl (.inl rfl))⟩
  · rw [effective_cons]
    constructor
    · rintro (⟨g, e, _⟩ | ⟨x, _⟩)
      · cases e
      · exact x
    · intro x
      refine .inr ⟨x, ?_⟩
      rintro (e | ⟨e, _⟩ | ⟨g, e, _⟩) <;> cases e
  · rw [present_cons]
    exact ⟨fun x => x.elim (fun e => nomatch e) And.right,
      fun x => .inr ⟨(fun e => nomatch e), x⟩⟩

/-- A host-verified resolution lifts a dispute and keeps the item that was in effect. -/
theorem resolve_restores (e : Effective a h p pl i) :
    InForce a (.resolve p pl i :: h) p pl i := by
  refine ⟨(effective_cons a _ h p pl i).mpr (.inr ⟨e, ?_⟩), fun x => ?_⟩
  · rintro (x | ⟨x, _⟩ | ⟨g, x, _⟩) <;> cases x
  · rcases (contested_cons a _ h p pl i).mp x with (x | ⟨g, x, _⟩) | ⟨_, n⟩
    · cases x
    · cases x
    · exact n (.inl rfl)

/-- An instruction issued while the tower had not determined its party's position confers
nothing: if every movement instruction of `p` in the history came without a determined position,
`p` holds none. -/
theorem instruction_before_position
    (early : ∀ newer g older, h = newer ++ .grant g :: older →
      Key p .movement .instruction g → ¬ Located older p) :
    ¬ Effective a h p .movement .instruction := by
  rintro ⟨newer, g, older, eq, k, ok, _⟩
  obtain ⟨e1, e2, e3⟩ := k
  have t := ok.1
  unfold Trusted at t
  rw [e3] at t
  exact early newer g older eq ⟨e1, e2, e3⟩ (e1 ▸ t.2.2.2.2.1)

/-- A movement instruction in effect came from the control tower by radio or directional light,
without a condition on an arrival or a departure, after the tower determined its party's
position; for a party whose operations need positive control it states a specific proceed and
the holds; and a following
instruction names an aircraft leader, other than its party and unambiguous, that was observed on
the movement area with an undisputed direct instruction and operating in accordance with it.  A
ramp tower's, the airport's, or the operator's authorization, an escort, or a radio is never
one. -/
theorem instruction_issued (e : Effective a h p .movement .instruction) :
    ∃ newer g older, h = newer ++ .grant g :: older ∧ Key p .movement .instruction g ∧
      g.source = .tower ∧ (g.medium = .radio ∨ g.medium = .light) ∧ g.conditional = false ∧
      Located older p ∧ (a.checks.member p = true → g.proceed = true ∧ g.holds = true) ∧
      (g.follows = true → g.leader ≠ p ∧ g.leader.flies = true ∧ g.distinct = true ∧
        Present older g.leader .movement ∧ Direct a older g.leader ∧
        ¬ Contested a older g.leader .movement .instruction ∧ Complies older g.leader) ∧
      ∀ front f back, newer = front ++ f :: back →
        ¬ Ends a p .movement .instruction (back ++ .grant g :: older) f := by
  obtain ⟨newer, g, older, eq, k, ok, live⟩ := e
  obtain ⟨e1, e2, e3⟩ := k
  obtain ⟨t, lead⟩ := ok
  unfold Trusted Issued at t
  rw [e3] at t
  obtain ⟨_, src, med, cond, loc, insp⟩ := t
  refine ⟨newer, g, older, eq, ⟨e1, e2, e3⟩, src, med, cond, e1 ▸ loc,
    fun ip => insp (by rw [e1]; exact ip), fun fl => ?_, live⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lead e3 fl
  exact ⟨e1 ▸ l1, l2, l3, l4, l5, l6, l7⟩

/-- Local permission and availability come only from the holder of the place's local authority,
and readiness evidence only from the holder that the airport names, never from the control
tower: a taxi instruction is none of them. -/
theorem local_issuer (e : Effective a h p pl i)
    (kind : i = .permission ∨ i = .available ∨ i = .ready) :
    ∃ newer g older, h = newer ++ .grant g :: older ∧ Key p pl i g ∧ g.source ≠ .tower ∧
      (i ≠ .ready → (pl = .parking ∧ g.source = a.gate) ∨ (pl = .ramp ∧ g.source = a.ramp)) ∧
      (i = .ready → g.source = a.readiness) := by
  obtain ⟨newer, g, older, eq, k, ok, _⟩ := e
  obtain ⟨e1, e2, e3⟩ := k
  refine ⟨newer, g, older, eq, ⟨e1, e2, e3⟩, ?_⟩
  have t := ok.1
  unfold Trusted at t
  rcases kind with rfl | rfl | rfl <;> rw [e3] at t
  · exact ⟨t.1, fun _ => e2 ▸ t.2, fun x => nomatch x⟩
  · exact ⟨t.1, fun _ => e2 ▸ t.2, fun x => nomatch x⟩
  · exact ⟨t.1, fun n => absurd rfl n, fun _ => t.2.1⟩


/-! ## Grants bound elsewhere -/

theorem effective_grant_other (g : Grant) (k : ¬ Key p pl i g) :
    Effective a (.grant g :: h) p pl i ↔ Effective a h p pl i := by
  rw [effective_cons]
  constructor
  · rintro (⟨g', e, k', _⟩ | ⟨x, _⟩)
    · cases e
      exact absurd k' k
    · exact x
  · intro x
    refine .inr ⟨x, ?_⟩
    rintro (e | ⟨e, _⟩ | ⟨g', e, k', _⟩)
    · cases e
    · cases e
    · cases e
      exact k k'

theorem contested_grant_other (g : Grant) (k : ¬ Key p pl i g) :
    Contested a (.grant g :: h) p pl i ↔ Contested a h p pl i := by
  rw [contested_cons]
  constructor
  · rintro ((e | ⟨g', e, k', _⟩) | ⟨x, _⟩)
    · cases e
    · cases e
      exact absurd k' k
    · exact x
  · intro x
    refine .inr ⟨x, ?_⟩
    rintro (e | ⟨g', e, k', _⟩)
    · cases e
    · cases e
      exact k k'

theorem inForce_grant_other (g : Grant) (k : ¬ (g.party = p ∧ g.place = pl)) (i : Item) :
    InForce a (.grant g :: h) p pl i ↔ InForce a h p pl i := by
  have k' : ¬ Key p pl i g := fun x => k ⟨x.1, x.2.1⟩
  unfold InForce
  rw [effective_grant_other g k', contested_grant_other g k']

theorem holds_grant_other (g : Grant) (k : ¬ (g.party = p ∧ g.place = .movement))
    (P : Terms → Prop) : Holds a (.grant g :: h) p P ↔ Holds a h p P := by
  have k' : ¬ Key p .movement .instruction g := fun x => k ⟨x.1, x.2.1⟩
  rw [holds_cons]
  constructor
  · rintro (⟨g', e, k'', _⟩ | ⟨x, _⟩)
    · cases e
      exact absurd k'' k'
    · exact x
  · intro x
    refine .inr ⟨x, ?_⟩
    rintro (e | ⟨e, _⟩ | ⟨g', e, k'', _⟩)
    · cases e
    · cases e
    · cases e
      exact k' k''

theorem followed_grant_other (g : Grant) (k : ¬ (g.party = p ∧ g.place = .movement)) :
    Followed a (.grant g :: h) p q → Followed a h p q := by
  rw [followed_cons]
  rintro (⟨g', e, k', _⟩ | ⟨x, _⟩)
  · cases e
    exact absurd ⟨k'.1, k'.2.1⟩ k
  · exact x

theorem follow_grant_other (g : Grant) (k : ¬ (g.party = p ∧ g.place = .movement)) :
    Followed a (.grant g :: h) p q ∧ ¬ Contested a (.grant g :: h) q .movement .instruction →
      Followed a h p q ∧ ¬ Contested a h q .movement .instruction := by
  rintro ⟨fd, nc⟩
  refine ⟨followed_grant_other g k fd, fun c => ?_⟩
  by_cases kq : Key q .movement .instruction g
  · rcases (followed_cons a _ h p q).mp fd with ⟨g', e, k', _⟩ | ⟨_, n⟩
    · cases e
      exact k ⟨k'.1, k'.2.1⟩
    · have nt : ¬ Trusted a h g := fun t =>
        n (.inr (.inr (.inr (.inr ⟨g, rfl, kq, t⟩))))
      exact nc ((contested_cons a _ h q .movement .instruction).mpr
        (.inl (.inr ⟨g, rfl, kq, nt⟩)))
  · exact nc ((contested_grant_other g kq).mpr c)

theorem instructed_grant_other (g : Grant) (k : ¬ (g.party = p ∧ g.place = .movement)) :
    Instructed a (.grant g :: h) p → Instructed a h p := by
  have k' : ¬ Key p .movement .instruction g := fun x => k ⟨x.1, x.2.1⟩
  unfold Instructed
  have pres : ∀ r, Present (.grant g :: h) p r ↔ Present h p r := fun r => by
    rw [present_cons]
    exact ⟨fun x => x.elim (fun e => nomatch e) And.right,
      fun x => .inr ⟨(fun e => nomatch e), x⟩⟩
  rintro (⟨hs, nc, fs, pos⟩ | ⟨ni, ag⟩)
  · refine .inl ⟨?_, fun x => nc ((contested_grant_other g k').mpr x), fun q hq => ?_,
      fun ip => (inForce_grant_other g k _).mp (pos ip)⟩
    · rw [holds_grant_other g k] at hs
      exact (latest_congr (fun _ _ _ => and_congr_right fun _ => or_congr (pres _)
        (pres _))) h |>.mp hs
    · exact follow_grant_other g k (fs q ((holds_grant_other g k _).mpr hq))
  · exact .inr ⟨ni, (inForce_grant_other g k _).mp ag⟩

theorem basic_grant_other (g : Grant) (k : ¬ (g.party = p ∧ g.place = pl)) (j : Finding) :
    Basic a h p pl j → Basic a (.grant g :: h) p pl j := by
  have inf := inForce_grant_other (a := a) (h := h) g k
  have rad : ∀ r, Radio (.grant g :: h) r ↔ Radio h r := fun r => by
    rw [radio_cons]
    exact ⟨fun x => x.elim (fun e => nomatch e) And.right, fun x => .inr ⟨(fun e => nomatch e), x⟩⟩
  have tr : Trained (.grant g :: h) p ↔ Trained h p := by
    rw [trained_cons]
    exact ⟨fun x => x.elim (fun e => nomatch e) And.right, fun x => .inr ⟨(fun e => nomatch e), x⟩⟩
  have pres : ∀ r r', Present (.grant g :: h) r r' ↔ Present h r r' := fun r r' => by
    rw [present_cons]
    exact ⟨fun x => x.elim (fun e => nomatch e) And.right, fun x => .inr ⟨(fun e => nomatch e), x⟩⟩
  have acc : Accompanied (.grant g :: h) p pl ↔ Accompanied h p pl := by
    rw [accompanied_cons]
    refine ⟨fun x => x.elim (fun e => nomatch e) And.right, fun x => .inr ⟨?_, x⟩⟩
    rintro (e | e | e | e) <;> cases e
  have ctl : Controlled a (.grant g :: h) p pl ↔ Controlled a h p pl := by
    unfold Controlled Escorted Measured
    rw [rad, rad, inf, inf, inf, inf, acc, pres]
  cases j
  case instruction =>
    rintro ⟨m, t, n⟩
    subst m
    exact ⟨rfl, t, fun x => n (instructed_grant_other g k x)⟩
  case training => exact fun ⟨r, n⟩ => ⟨r, fun x => n (tr.mp x)⟩
  case control => exact fun ⟨r, n⟩ => ⟨r, fun x => n (ctl.mp x)⟩
  case permission => exact fun ⟨l, n⟩ => ⟨l, fun x => n ((inf _).mp x)⟩
  case availability => exact fun ⟨l, n⟩ => ⟨l, fun x => n ((inf _).mp x)⟩
  case readiness => exact fun ⟨l, n⟩ => ⟨l, fun x => n ((inf _).mp x)⟩
  case necessity => exact fun ⟨l, n⟩ => ⟨l, fun x => n ((inf _).mp x)⟩
  case unknown =>
    rintro (x | x | ⟨m, t, n, fo⟩)
    · exact .inl x
    · exact .inr (.inl x)
    · subst m
      have k' : ¬ Key p .movement .instruction g := fun x => k ⟨x.1, x.2.1⟩
      refine .inr (.inr ⟨rfl, t, fun y => n (instructed_grant_other g k y), ?_⟩)
      rw [foreign_cons]
      refine .inr ⟨fo, ?_⟩
      rintro (e | ⟨e, _⟩ | ⟨g', e, k'', _⟩)
      · cases e
      · cases e
      · cases e
        exact k' k''
  all_goals exact id

/-- A grant bound to another party or place than the entry's, other than a grant to the escort at
that place, cannot authorize the entry.  The escort's own grants there bear on a party that relies
on the escort, whose findings include the escort's authority. -/
theorem grant_elsewhere (g : Grant) (other : ¬ (g.party = p ∧ g.place = pl))
    (notEscort : ¬ (g.party = .escort ∧ g.place = pl)) :
    Authorized a (.grant g :: h) p pl → Authorized a h p pl := by
  intro all j miss
  apply all j
  have inf := inForce_grant_other (a := a) (h := h) g other
  have rad : Radio (.grant g :: h) p ↔ Radio h p := by
    rw [radio_cons]
    exact ⟨fun x => x.elim (fun e => nomatch e) And.right, fun x => .inr ⟨(fun e => nomatch e), x⟩⟩
  have uses : UsesEscort a h p pl → UsesEscort a (.grant g :: h) p pl :=
    fun ⟨r, t, ne, es, nr, nm⟩ => ⟨r, t, ne, (inf _).mpr es, fun x => nr (rad.mp x),
      fun x => nm ⟨(inf _).mp x.1, (inf _).mp x.2⟩⟩
  cases j
  case escortAuthority =>
    obtain ⟨u, k, nk, b⟩ := miss
    exact ⟨uses u, k, nk, basic_grant_other g notEscort k b⟩
  case escortTraining =>
    obtain ⟨u, n⟩ := miss
    refine ⟨uses u, fun x => n ?_⟩
    rw [trained_cons] at x
    exact x.elim (fun e => nomatch e) And.right
  all_goals simp only [Missing] at miss ⊢; exact basic_grant_other g other _ miss

/-! ## Areas -/

/-- Histories in which every observed entry of an absent party had the evidence that it needed
hold no unresolved entry. -/
theorem evidenced_clean (evidenced : ∀ newer p pl older, h = newer ++ .enter p pl :: older →
    ¬ Present older p pl → Authorized a older p pl) (p : Party) (pl : Place) :
    ¬ Unresolved a h p pl :=
  fun ⟨newer, older, eq, out, un, _⟩ => un (evidenced newer p pl older eq out)

/-- The executable check of a whole history: every observed entry of an absent party had the
evidence that it needed. -/
theorem evidenced_iff (a : Airport) :
    ∀ h : List Fact, evidenced a h = true ↔
      ∀ newer p pl older, h = newer ++ .enter p pl :: older → ¬ Present older p pl →
        Authorized a older p pl
  | [] => iff_of_true rfl fun newer _ _ _ eq => by cases newer <;> cases eq
  | f :: h => by
    have rest := evidenced_iff a h
    have tail : (∀ newer p pl older, f :: h = newer ++ .enter p pl :: older →
        ¬ Present older p pl → Authorized a older p pl) ↔
        ((∀ p pl, f = .enter p pl → ¬ Present h p pl → Authorized a h p pl) ∧
          ∀ newer p pl older, h = newer ++ .enter p pl :: older → ¬ Present older p pl →
            Authorized a older p pl) := by
      constructor
      · intro all
        exact ⟨fun p pl e => all [] p pl h (by rw [e]; rfl),
          fun newer p pl older eq => all (f :: newer) p pl older (by rw [eq]; rfl)⟩
      · rintro ⟨top, below⟩ newer p pl older eq
        cases newer with
        | nil =>
          have e := List.cons.inj eq
          rw [← e.2]
          exact top p pl e.1
        | cons z newer => exact below newer p pl older (List.cons.inj eq).2
    rw [tail, ← rest]
    cases f
    case enter p pl =>
      show ((((run a h).status p).present.has pl || (decide a (run a h) p pl).clean) &&
        evidenced a h) = true ↔ _
      rw [Bool.and_eq_true, Bool.or_eq_true, (run_represents a h).present, clean_iff]
      constructor
      · rintro ⟨c, l⟩
        refine ⟨fun q r e out => ?_, l⟩
        cases e
        exact c.resolve_left out
      · rintro ⟨c, l⟩
        refine ⟨?_, l⟩
        by_cases pr : Present h p pl
        · exact .inl pr
        · exact .inr (c p pl rfl pr)
    all_goals exact ⟨fun l => ⟨fun _ _ e => Fact.noConfusion e, l⟩, And.right⟩

/-- An aircraft may enter the movement area exactly when a tower operates and it is instructed
(`Instructed`); the airport's duties toward pedestrians and ground vehicles never apply to it. -/
theorem aircraft_movement (a : Airport) (h : List Fact) (p : Party) (flies : p.flies = true) :
    Authorized a h p .movement ↔ a.tower = true ∧ Instructed a h p := by
  constructor
  · intro all
    have t : a.tower = true := by
      cases ht : a.tower
      · exact absurd (.inl ⟨flies, .inr ⟨rfl, ht⟩⟩) (all .unknown)
      · rfl
    exact ⟨t, Classical.byContradiction fun n => all .instruction ⟨rfl, t, n⟩⟩
  · rintro ⟨t, ins⟩ k miss
    have nr : ¬ Regulated a p .movement := fun r => by rw [r.1] at flies; cases flies
    cases k
    case permission | availability | readiness =>
      exact miss.1.2.elim (fun x => nomatch x) (fun x => nomatch x)
    case instruction => exact miss.2.2 ins
    case procedures | necessity | training | control => exact nr miss.1
    case escortAuthority | escortTraining => exact nr miss.1.1
    case unknown =>
      rcases miss with ⟨_, s | ⟨_, nt⟩⟩ | ⟨nf, _⟩ | ⟨_, _, n, _⟩
      · cases s
      · rw [t] at nt; cases nt
      · rw [flies] at nf; cases nf
      · exact n ins

/-- No rule of the model authorizes an aircraft in a safety area. -/
theorem aircraft_safety (a : Airport) (h : List Fact) (p : Party) (flies : p.flies = true) :
    ¬ Authorized a h p .safety :=
  fun all => all .unknown (.inl ⟨flies, .inl rfl⟩)

/-- A pedestrian or ground vehicle may enter the movement area or a safety area of a covered
airport exactly when §139.329 holds there (procedures, operational necessity, current training,
and the control that the tower's operation selects in `Controlled`); when it relies on the
escort, the escort's own requirements there other than training hold and its training is current;
and, on the movement area with an operating tower, it is instructed (`Instructed`). -/
theorem ground_regulated (a : Airport) (h : List Fact) (p : Party) (pl : Place)
    (ground : p.flies = false) (area : pl = .movement ∨ pl = .safety)
    (covered : a.covered = true) :
    Authorized a h p pl ↔
      (pl = .movement → a.tower = true → Instructed a h p) ∧ a.procedures = true ∧
        InForce a h p pl .necessity ∧ Trained h p ∧ Controlled a h p pl ∧
        (UsesEscort a h p pl → (∀ k, k ≠ .training → ¬ Basic a h .escort pl k) ∧
          Trained h .escort) := by
  have reg : Regulated a p pl := ⟨ground, area, covered⟩
  have nl : ¬ Local a p pl := by
    rcases area with rfl | rfl <;> rintro ⟨_, l | l⟩ <;> cases l
  constructor
  · intro all
    refine ⟨fun m t => Classical.byContradiction fun no => all .instruction ⟨m, t, no⟩, ?_, ?_,
      ?_, ?_, fun u => ⟨fun k nk b => all .escortAuthority ⟨u, k, nk, b⟩,
        Classical.byContradiction fun no => all .escortTraining ⟨u, no⟩⟩⟩
    · cases hp : a.procedures
      · exact absurd ⟨reg, hp⟩ (all .procedures)
      · rfl
    · exact Classical.byContradiction fun no => all .necessity ⟨reg, no⟩
    · exact Classical.byContradiction fun no => all .training ⟨reg, no⟩
    · exact Classical.byContradiction fun no => all .control ⟨reg, no⟩
  · rintro ⟨ins, proc, need, tr, ctl, esc⟩ k miss
    cases k
    case permission | availability | readiness => exact nl miss.1
    case instruction => exact miss.2.2 (ins miss.1 miss.2.1)
    case procedures => exact absurd (proc.symm.trans miss.2) (by decide)
    case necessity => exact miss.2 need
    case training => exact miss.2 tr
    case control => exact miss.2 ctl
    case escortAuthority =>
      obtain ⟨u, k, nk, b⟩ := miss
      exact (esc u).1 k nk b
    case escortTraining => exact miss.2 (esc miss.1).2
    case unknown =>
      rcases miss with ⟨f, _⟩ | ⟨_, _, n⟩ | ⟨m, t, n, _⟩
      · rw [ground] at f; cases f
      · rw [covered] at n; cases n
      · exact n (ins m t)

/-- With an operating tower, a party whose operations need positive control may enter the
movement area only under an undisputed movement instruction in effect, from the tower by radio or
light after the tower determined its position, that states a specific proceed and the holds, with
evidence of the tower's positive control in force; an agreement never suffices. -/
theorem airfield_check (tower : a.tower = true) (checks : a.checks.member p = true)
    (auth : Authorized a h p .movement) :
    InForce a h p .movement .positive ∧ ¬ Contested a h p .movement .instruction ∧
      ∃ newer g older, h = newer ++ .grant g :: older ∧ Key p .movement .instruction g ∧
        Valid a older g ∧ g.source = .tower ∧ (g.medium = .radio ∨ g.medium = .light) ∧
        Located older p ∧ g.proceed = true ∧ g.holds = true ∧
        ∀ front f back, newer = front ++ f :: back →
          ¬ Ends a p .movement .instruction (back ++ .grant g :: older) f := by
  have ins : Instructed a h p :=
    Classical.byContradiction fun no => auth .instruction ⟨rfl, tower, no⟩
  rcases ins with ⟨hs, nc, _, pos⟩ | ⟨n, _⟩
  · obtain ⟨newer, g, older, eq, k, ⟨v, _⟩, live⟩ := hs
    obtain ⟨e1, e2, e3⟩ := k
    have t := v.1
    unfold Trusted Issued at t
    rw [e3] at t
    obtain ⟨_, src, med, _, loc, insp⟩ := t
    have pc := insp (by rw [e1]; exact checks)
    exact ⟨pos checks, nc, newer, g, older, eq, ⟨e1, e2, e3⟩, v, src, med, e1 ▸ loc, pc.1, pc.2,
      live⟩
  · rw [checks] at n
    cases n

end Demos.ATC.Apron
