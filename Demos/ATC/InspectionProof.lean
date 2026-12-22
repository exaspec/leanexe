module

public import Demos.ATC.Inspection

@[expose] public section

/-! The checker's evidence is the specification's evidence after every history (`run_eq`), so
the criteria give the same grade on both (`grade_run`).  The remaining theorems state the
properties that the request names: an event that neither triggers a key nor carries it leaves
the key's evidence alone, events before a trigger count for nothing, a dissemination's or a
notification's duty lies after its report key's raise, a late action still counts as an action,
the manual's schedule leaves the special triggers alone, an irregular key's evidence stays as it
was before it became irregular and its grade is failed or inconsistent, a failed grade never
becomes met, a duty fails only on a lapse while it was due and regular, a standard is met only on
a judgment that it is satisfied, and an inventory's grade is met only when every key in it is
met. -/

namespace Demos.ATC.Inspection

/-! ## Histories -/

theorem witness_cons {α : Type} (x f : α) (h : List α) (P : List α → Prop) :
    (∃ newer older, f :: h = newer ++ x :: older ∧ P older) ↔
      (f = x ∧ P h) ∨ ∃ newer older, h = newer ++ x :: older ∧ P older := by
  constructor
  · rintro ⟨newer, older, eq, p⟩
    cases newer with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inl ⟨rfl, p⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inr ⟨ys, older, rfl, p⟩
  · rintro (⟨rfl, p⟩ | ⟨newer, older, rfl, p⟩)
    · exact ⟨[], h, rfl, p⟩
    · exact ⟨f :: newer, older, rfl, p⟩

theorem raised_cons (f : Event) (h : List Event) (k : Key) :
    Raised (f :: h) k ↔ triggers k f = true ∨ Raised h k := by
  unfold Raised
  constructor
  · rintro ⟨g, hg, t⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact .inl t
    · exact .inr ⟨g, hg, t⟩
  · rintro (t | ⟨g, hg, t⟩)
    · exact ⟨f, List.mem_cons_self, t⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, t⟩

theorem due_cons (f : Event) (h : List Event) (k : Key) :
    Due (f :: h) k ↔ triggers k f = true ∨ (f ≠ .discharge k ∧ f ≠ .lapse k ∧ Due h k) := by
  constructor
  · rintro ⟨newer, g, older, eq, t, nd, nl⟩
    cases newer with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inl t
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      simp only [List.mem_cons, not_or] at nd nl
      exact .inr ⟨fun x => nd.1 x.symm, fun x => nl.1 x.symm, ys, g, older, rfl, t, nd.2, nl.2⟩
  · rintro (t | ⟨nd, nl, newer, g, older, rfl, t, nd', nl'⟩)
    · exact ⟨[], f, h, rfl, t, nofun, nofun⟩
    · refine ⟨f :: newer, g, older, rfl, t, ?_, ?_⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun x => nd x.symm, nd'⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun x => nl x.symm, nl'⟩

theorem missed_cons (f : Event) (h : List Event) (k : Key) :
    Missed (f :: h) k ↔ (f = .lapse k ∧ Due h k) ∨ Missed h k :=
  witness_cons _ _ _ _

theorem acted_cons (f : Event) (h : List Event) (k : Key) :
    Acted (f :: h) k ↔ (f = .discharge k ∧ Raised h k) ∨ Acted h k :=
  witness_cons _ _ _ _

theorem irregular_cons (f : Event) (h : List Event) (k : Key) :
    Irregular (f :: h) k ↔ Breaks k h f ∨ Irregular h k := by
  constructor
  · rintro ⟨newer, x, older, eq, p⟩
    cases newer with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inl p
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inr ⟨ys, x, older, rfl, p⟩
  · rintro (p | ⟨newer, x, older, rfl, p⟩)
    · exact ⟨[], f, h, rfl, p⟩
    · exact ⟨f :: newer, x, older, rfl, p⟩

theorem says_cons (f : Event) (h : List Event) (k : Key) (p : Point) (b : Bool) :
    Says (f :: h) k p b ↔
      (f = .judge k p b ∧ ((p.action = true ∧ Acted h k) ∨
        (p.action = false ∧ (k.kind.standing = true ∨ Raised h k)))) ∨ Says h k p b :=
  witness_cons _ _ _ (fun older => (p.action = true ∧ Acted older k) ∨
    (p.action = false ∧ (k.kind.standing = true ∨ Raised older k)))

theorem raised_nil (k : Key) : ¬ Raised [] k := nofun

theorem due_nil (k : Key) : ¬ Due [] k := by
  rintro ⟨newer, f, older, eq, -⟩
  cases newer <;> cases eq

theorem missed_nil (k : Key) : ¬ Missed [] k := by
  rintro ⟨newer, older, eq, -⟩
  cases newer <;> cases eq

theorem acted_nil (k : Key) : ¬ Acted [] k := by
  rintro ⟨newer, older, eq, -⟩
  cases newer <;> cases eq

theorem irregular_nil (k : Key) : ¬ Irregular [] k := by
  rintro ⟨newer, f, older, eq, -⟩
  cases newer <;> cases eq

theorem says_nil (k : Key) (p : Point) (b : Bool) : ¬ Says [] k p b := by
  rintro ⟨newer, older, eq, -⟩
  cases newer <;> cases eq

/-! ## Values -/

theorem Values.read_put (s : Values) (p q : Point) (b : Bool) :
    (s.put p b).read q = if q = p then (s.read q).note b else s.read q := by
  cases p <;> cases q <;> rfl

theorem Values.read_ofFun (f : Point → Value) (p : Point) : (Values.ofFun f).read p = f p := by
  cases p <;> rfl

theorem Values.ext_read {s t : Values} (h : ∀ p, s.read p = t.read p) : s = t := by
  cases s
  cases t
  have := h
  simp only [Values.mk.injEq]
  exact ⟨h .requires, h .present, h .content, h .retention, h .dated, h .familiarity,
    h .emergency, h .notam, h .pedestrians, h .discrepancy, h .qualified, h .category, h .safety,
    h .recipient, h .channel, h .removal, h .placement, h .materials, h .commencement,
    h .available, h .insufficient⟩

theorem Value.ofPair_note (y n b : Bool) :
    (Value.ofPair y n).note b = Value.ofPair (y || b) (n || !b) := by
  cases y <;> cases n <;> cases b <;> rfl

theorem Key.same_iff (k l : Key) : k.same l = true ↔ k = l := by
  cases k
  cases l
  simp [Key.same, and_assoc]

/-! ## The checker's evidence -/

theorem Key.same_eq (k l : Key) : k.same l = decide (k = l) := by
  rw [Bool.eq_iff_iff, Key.same_iff, decide_eq_true_iff]

theorem opens_eq (k r : Key) : opens k r = triggers k (.raise r) := by
  unfold opens triggers
  rw [Key.same_eq]

theorem of_key (h : List Event) (k : Key) : (Evidence.of h k).key = k := rfl

theorem read_key (h : List Event) (k : Key) : (Evidence.read h k).key = k := rfl

theorem Key.answers_self (k : Key) : k.answers k = false := by
  rcases k with ⟨kind, id, other⟩
  cases kind <;> rfl

/-! ## The settled history -/

open Classical in
theorem settled_cons (f : Event) (h : List Event) (k : Key) :
    settled k (f :: h) =
      if Irregular h k then settled k h else if Breaks k h f then h else f :: h := rfl

/-- While `k` is regular, its settled history is the history. -/
theorem settled_regular (k : Key) : ∀ h : List Event, ¬ Irregular h k → settled k h = h
  | [] => fun _ => rfl
  | f :: h => fun n => by
    rw [irregular_cons, not_or] at n
    rw [settled_cons, ite_eq_right n.2, ite_eq_right n.1]

theorem settled_suffix (k : Key) : ∀ h : List Event, ∃ n, h = n ++ settled k h
  | [] => ⟨[], rfl⟩
  | f :: h => by
    rw [settled_cons]
    split
    · obtain ⟨n, e⟩ := settled_suffix k h
      exact ⟨f :: n, by rw [List.cons_append, ← e]⟩
    · split
      · exact ⟨[f], rfl⟩
      · exact ⟨[], rfl⟩

/-- The settled history is regular. -/
theorem settled_clean (k : Key) : ∀ h : List Event, ¬ Irregular (settled k h) k
  | [] => irregular_nil k
  | f :: h => by
    rw [settled_cons]
    split
    · exact settled_clean k h
    · next n =>
      split
      · exact n
      · next nb =>
        rw [irregular_cons]
        exact fun x => x.elim nb n

/-- Later events extend the settled history or leave it as it is. -/
theorem settled_append (k : Key) (h : List Event) :
    ∀ newer : List Event, ∃ n, settled k (newer ++ h) = n ++ settled k h
  | [] => ⟨[], rfl⟩
  | f :: newer => by
    obtain ⟨n, e⟩ := settled_append k h newer
    rw [List.cons_append, settled_cons]
    split
    · exact ⟨n, e⟩
    · next ni =>
      rw [settled_regular k _ ni] at e
      split
      · exact ⟨n, e⟩
      · exact ⟨f :: n, by rw [e]; rfl⟩

/-- An irregular key's settled history is the history before the first event that broke the
rule of one trigger. -/
theorem settled_irregular (k : Key) : ∀ h : List Event, Irregular h k →
    ∃ newer f, h = newer ++ f :: settled k h ∧ Breaks k (settled k h) f
  | [] => fun x => absurd x (irregular_nil k)
  | f :: h => fun hi => by
    rw [settled_cons]
    split
    · next i =>
      obtain ⟨newer, g, e, b⟩ := settled_irregular k h i
      exact ⟨f :: newer, g, by rw [List.cons_append, ← e], b⟩
    · next ni =>
      split
      · next b => exact ⟨[], f, rfl, b⟩
      · next nb =>
        rw [irregular_cons] at hi
        exact absurd hi (fun x => x.elim nb ni)

/-! ## The checker's evidence -/

theorem advance_irregular (e : Evidence) (x : Act) (hi : e.irregular = true) :
    advance e x = e := by
  unfold advance
  rw [ite_eq_left hi]

theorem advance_raise (e : Evidence) (r : Key) (hi : e.irregular = false) :
    advance e (Event.raise r).act =
      if opens e.key r then
        (if e.raised then { e with irregular := true } else { e with raised := true, due := true })
      else if (e.key.kind.relayed || e.key.kind.standing) && r.same e.key then
        { e with irregular := true }
      else e := by
  unfold advance
  rw [hi]
  rfl

theorem advance_discharge (e : Evidence) (r : Key) (hi : e.irregular = false) :
    advance e (Event.discharge r).act =
      if r.same e.key then { e with acted := e.acted || e.raised, due := false } else e := by
  unfold advance
  rw [hi]
  rfl

theorem advance_lapse (e : Evidence) (r : Key) (hi : e.irregular = false) :
    advance e (Event.lapse r).act =
      if r.same e.key then { e with missed := e.missed || e.due, due := false } else e := by
  unfold advance
  rw [hi]
  rfl

theorem advance_judge (e : Evidence) (r : Key) (p : Point) (b : Bool) (hi : e.irregular = false) :
    advance e (Event.judge r p b).act =
      if r.same e.key then
        (if (p.action && e.acted) || (!p.action && (e.key.kind.standing || e.raised)) then
          { e with values := e.values.put p b } else e)
      else e := by
  unfold advance
  rw [hi]
  rfl

theorem triggers_other (k : Key) (r : Key) (p : Point) (b : Bool) :
    triggers k (.discharge r) = false ∧ triggers k (.lapse r) = false ∧
      triggers k (.judge r p b) = false := ⟨rfl, rfl, rfl⟩

open Classical in
theorem read_raised (h : List Event) (k : Key) :
    (Evidence.read h k).raised = decide (Raised h k) := rfl

open Classical in
/-- An event that breaks the rule of one trigger marks the evidence irregular and changes
nothing else. -/
theorem read_break (h : List Event) (k : Key) (f : Event) (b : Breaks k h f) :
    advance (Evidence.read h k) f.act = { Evidence.read h k with irregular := true } := by
  rcases b with ⟨t, ra⟩ | ⟨o, rfl⟩
  · cases f with
    | raise r =>
      have hr : (Evidence.read h k).raised = true := by
        rw [read_raised]
        exact decide_eq_true ra
      rw [advance_raise _ _ rfl, read_key, opens_eq, ite_eq_left t, ite_eq_left hr]
      rfl
    | discharge r => cases t
    | lapse r => cases t
    | judge r p b => cases t
  · rw [advance_raise _ _ rfl, read_key, opens_eq]
    have t : triggers k (.raise k) = false := by
      simp only [Bool.or_eq_true] at o
      rcases o with o | o
      · simp [triggers, o, Key.answers_self]
      · cases hr : k.kind.relayed <;> simp [triggers, hr, o, Key.answers_self]
    rw [ite_eq_right (by simp [t]), ite_eq_left (by simp [o, (Key.same_iff _ _).mpr rfl])]
    rfl

open Classical in
/-- An event that keeps the rule of one trigger changes the evidence read from the history as the
history predicates do. -/
theorem read_step (h : List Event) (k : Key) (f : Event) (nb : ¬ Breaks k h f) :
    advance (Evidence.read h k) f.act = Evidence.read (f :: h) k := by
  simp only [Breaks, not_or, not_and] at nb
  cases f with
  | raise r =>
    rw [advance_raise _ _ rfl, read_key, opens_eq]
    by_cases t : triggers k (.raise r) = true
    · rw [ite_eq_left t, read_raised, decide_eq_false (nb.1 t)]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons, t]
    · rw [ite_eq_right t]
      have o : ¬ ((k.kind.relayed || k.kind.standing) && r.same k) = true := by
        simp only [Bool.and_eq_true, Key.same_iff]
        rintro ⟨o, rfl⟩
        exact nb.2 o rfl
      rw [ite_eq_right o]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons, t]
  | discharge r =>
    rw [advance_discharge _ _ rfl, read_key]
    by_cases e : r = k
    · subst e
      rw [ite_eq_left ((Key.same_iff _ _).mpr rfl)]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons,
        triggers, Bool.or_comm]
    · rw [ite_eq_right (fun c => e ((Key.same_iff _ _).mp c))]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons,
        triggers, e]
  | lapse r =>
    rw [advance_lapse _ _ rfl, read_key]
    by_cases e : r = k
    · subst e
      rw [ite_eq_left ((Key.same_iff _ _).mpr rfl)]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons,
        triggers, Bool.or_comm]
    · rw [ite_eq_right (fun c => e ((Key.same_iff _ _).mp c))]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons,
        triggers, e]
  | judge r p b =>
    rw [advance_judge _ _ _ _ rfl, read_key]
    by_cases e : r = k
    · subst e
      rw [ite_eq_left ((Key.same_iff _ _).mpr rfl)]
      by_cases c : (p.action = true ∧ Acted h r) ∨
          (p.action = false ∧ (r.kind.standing = true ∨ Raised h r))
      · have c' : ((p.action && (Evidence.read h r).acted) ||
            (!p.action && (r.kind.standing || (Evidence.read h r).raised))) = true := by
          cases hp : p.action <;> simp_all [Evidence.read]
        rw [ite_eq_left c']
        simp only [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons,
          says_cons, triggers, reduceCtorEq, false_or, false_and, Event.judge.injEq,
          true_and, ne_eq, not_false_eq_true, Evidence.mk.injEq, and_true, Bool.false_eq_true]
        apply Values.ext_read
        intro q
        rw [Values.read_put, Values.read_ofFun, Values.read_ofFun]
        by_cases hq : q = p
        · subst hq
          simp [Value.ofPair_note, c, Bool.or_comm]
        · simp [hq, Ne.symm hq]
      · have c' : ¬ ((p.action && (Evidence.read h r).acted) ||
            (!p.action && (r.kind.standing || (Evidence.read h r).raised))) = true := by
          cases hp : p.action <;> simp_all [Evidence.read]
        rw [ite_eq_right c']
        simp only [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons,
          says_cons, triggers, reduceCtorEq, false_or, false_and, Event.judge.injEq,
          true_and, ne_eq, not_false_eq_true, Evidence.mk.injEq, and_true, Bool.false_eq_true]
        apply Values.ext_read
        intro q
        rw [Values.read_ofFun, Values.read_ofFun]
        by_cases hq : q = p
        · subst hq
          simp [c]
        · simp [Ne.symm hq]
    · rw [ite_eq_right (fun c => e ((Key.same_iff _ _).mp c))]
      simp [Evidence.read, raised_cons, due_cons, missed_cons, acted_cons, says_cons,
        triggers, e]

open Classical in
theorem of_regular (h : List Event) (k : Key) (n : ¬ Irregular h k) :
    Evidence.of h k = Evidence.read h k := by
  simp only [Evidence.of, settled_regular k h n, decide_eq_false n]
  rfl

open Classical in
theorem advance_of (h : List Event) (k : Key) (f : Event) :
    advance (Evidence.of h k) f.act = Evidence.of (f :: h) k := by
  by_cases i : Irregular h k
  · rw [advance_irregular _ _ (decide_eq_true i)]
    simp only [Evidence.of, settled_cons, ite_eq_left i, decide_eq_true i,
      decide_eq_true ((irregular_cons f h k).mpr (.inr i))]
  · rw [of_regular h k i]
    by_cases b : Breaks k h f
    · rw [read_break h k f b]
      simp only [Evidence.of, settled_cons, ite_eq_right i, ite_eq_left b,
        decide_eq_true ((irregular_cons f h k).mpr (.inl b))]
    · rw [read_step h k f b]
      have n : ¬ Irregular (f :: h) k := by
        rw [irregular_cons]
        exact fun x => x.elim b i
      rw [of_regular _ k n]

theorem run_eq (k : Key) : ∀ h : List Event, run k h = Evidence.of h k
  | [] => by
    rw [of_regular [] k (irregular_nil k)]
    simp only [run, blank, Evidence.read, raised_nil, due_nil, missed_nil, acted_nil,
      says_nil, decide_false]
    rfl
  | f :: h => by rw [run, run_eq k h, advance_of]

/-- The criteria give the same grade on the checker's evidence as on the specification's. -/
theorem grade_run (a : Airport) (f : Finding) (h : List Event) (k r : Key) :
    grade a f (run k h) (run r h) = Graded a f h k r := by
  rw [run_eq, run_eq]
  rfl

theorem fits_run (f : Finding) (h : List Event) (k r : Key) :
    fits f (run k h) (run r h) = fits f (Evidence.of h k) (Evidence.of h r) := by
  rw [run_eq, run_eq]

/-! ## Keys -/

/-- The events that can change the evidence of `k`: its triggers and the events of its own
key. -/
def Event.touches (k : Key) (f : Event) : Bool := triggers k f || f.key.same k

theorem advance_untouched (e : Evidence) (f : Event) (n : f.touches e.key = false) :
    advance e f.act = e := by
  cases hi : e.irregular
  · simp only [Event.touches, Bool.or_eq_false_iff] at n
    cases f with
    | raise r =>
      rw [advance_raise _ _ hi, opens_eq, ite_eq_right (by simp [n.1])]
      simp only [Event.key] at n
      rw [ite_eq_right (by simp [n.2])]
    | discharge r => rw [advance_discharge _ _ hi, ite_eq_right (by simpa [Event.key] using n.2)]
    | lapse r => rw [advance_lapse _ _ hi, ite_eq_right (by simpa [Event.key] using n.2)]
    | judge r p b =>
      rw [advance_judge _ _ _ _ hi, ite_eq_right (by simpa [Event.key] using n.2)]
  · exact advance_irregular _ _ hi

/-- An event that neither triggers `k` nor carries its key leaves the evidence of `k` as it
was. -/
theorem of_other (f : Event) (h : List Event) (k : Key) (n : f.touches k = false) :
    Evidence.of (f :: h) k = Evidence.of h k := by
  rw [← advance_of, advance_untouched _ _ (by rwa [of_key])]

/-- The evidence of `k` is the evidence of the history's events that touch `k`: the events of
every other key, among them a discharge or a lapse of an overlapping duty, leave it alone. -/
theorem only_own (k : Key) : ∀ h : List Event,
    Evidence.of h k = Evidence.of (h.filter fun f => f.touches k) k
  | [] => rfl
  | f :: h => by
    by_cases e : f.touches k = true
    · rw [List.filter_cons_of_pos e, ← advance_of, ← advance_of, only_own k h]
    · rw [List.filter_cons_of_neg e, of_other _ _ _ (by simpa using e), only_own k h]

theorem advance_blank (k : Key) (f : Event) (ns : k.kind.standing = false)
    (nt : triggers k f = false) (nr : f ≠ .raise k) : advance (blank k) f.act = blank k := by
  cases f with
  | raise r =>
    rw [advance_raise _ _ rfl, opens_eq, ite_eq_right (by simp [blank, nt])]
    rw [ite_eq_right]
    simp only [blank, Bool.and_eq_true, Key.same_iff, not_and]
    exact fun _ e => nr (by rw [e])
  | discharge r =>
    rw [advance_discharge _ _ rfl]
    split <;> rfl
  | lapse r =>
    rw [advance_lapse _ _ rfl]
    split <;> rfl
  | judge r p b =>
    rw [advance_judge _ _ _ _ rfl]
    split
    · rw [ite_eq_right (by cases p.action <;> simp [blank, ns])]
    · rfl

theorem run_blank (k : Key) (ns : k.kind.standing = false) :
    ∀ older : List Event, (∀ f ∈ older, triggers k f = false ∧ f ≠ .raise k) →
      run k older = blank k
  | [] => fun _ => rfl
  | f :: older => fun nt => by
    rw [run, run_blank k ns older (fun g hg => nt g (List.mem_cons_of_mem _ hg))]
    exact advance_blank k f ns (nt f List.mem_cons_self).1 (nt f List.mem_cons_self).2

/-- Events of a key with a trigger before its first trigger count for nothing: no discharge,
lapse, or judgment reported before the trigger reaches its evidence. -/
theorem before_raise (k : Key) (ns : k.kind.standing = false) (newer older : List Event)
    (nt : ∀ f ∈ older, triggers k f = false ∧ f ≠ .raise k) :
    Evidence.of (newer ++ older) k = Evidence.of newer k := by
  rw [← run_eq, ← run_eq]
  induction newer with
  | nil => exact run_blank k ns older nt
  | cons f newer ih => rw [List.cons_append, run, run, ih]

/-- The trigger of a dissemination or a notification is its report key's raise: a lapse while it
is due, or a discharge after its trigger, lies after a raise of a condition that the key
answers. -/
theorem relayed_after_report (h : List Event) (k : Key) (hk : k.kind.relayed = true)
    (d : Missed h k ∨ Acted h k) :
    ∃ newer x older, h = newer ++ x :: older ∧ (x = .lapse k ∨ x = .discharge k) ∧
      ∃ r, k.answers r = true ∧ Event.raise r ∈ older := by
  have raised : ∀ older, Raised older k → ∃ r, k.answers r = true ∧ Event.raise r ∈ older := by
    rintro older ⟨f, hf, t⟩
    cases f with
    | raise r => exact ⟨r, by simpa [triggers, hk] using t, hf⟩
    | discharge r => cases t
    | lapse r => cases t
    | judge r p b => cases t
  rcases d with ⟨newer, older, rfl, ⟨n, f, o, rfl, t, -⟩⟩ | ⟨newer, older, rfl, ra⟩
  · exact ⟨newer, _, _, rfl, .inl rfl, raised _ ⟨f, by simp, t⟩⟩
  · exact ⟨newer, _, _, rfl, .inr rfl, raised _ ra⟩

/-- A late action still counts as the action that its record, topics, and channel describe. -/
theorem late_action (h : List Event) (k : Key) (m : Missed h k) :
    Acted (.discharge k :: h) k := by
  obtain ⟨newer, older, rfl, ⟨n, f, o, rfl, t, -⟩⟩ := m
  exact ⟨[], _, rfl, ⟨f, by simp, t⟩⟩

/-! ## The airport's manual -/

/-- The manual's schedule changes no grade of a key other than a scheduled inspection period:
it never overrides the duty of an unusual condition or of an accident or incident. -/
theorem manual_scheduled_only (a : Airport) (m : Value) (f : Finding) (e r : Evidence)
    (hd : e.key.kind ≠ .daily) (hm : e.key.kind ≠ .manual) :
    grade { a with manual := m } f e r = grade a f e r := by
  have hs : inspectionScope { a with manual := m } e = inspectionScope a e := by
    unfold inspectionScope
    cases c : e.key.kind <;> simp_all
  cases f <;> simp only [grade, baseGrade, scope, hs] <;> rfl

/-! ## Monotone evidence -/

theorem raised_append (newer h : List Event) (k : Key) (x : Raised h k) :
    Raised (newer ++ h) k := by
  obtain ⟨f, hf, t⟩ := x
  exact ⟨f, List.mem_append_right _ hf, t⟩

theorem acted_append (newer h : List Event) (k : Key) (x : Acted h k) : Acted (newer ++ h) k := by
  obtain ⟨n, o, rfl, d⟩ := x
  exact ⟨newer ++ n, o, by simp, d⟩

theorem irregular_append (newer h : List Event) (k : Key) (x : Irregular h k) :
    Irregular (newer ++ h) k := by
  obtain ⟨n, f, o, rfl, d⟩ := x
  exact ⟨newer ++ n, f, o, by simp, d⟩

theorem missed_append (newer h : List Event) (k : Key) (x : Missed h k) :
    Missed (newer ++ h) k := by
  obtain ⟨n, o, rfl, d⟩ := x
  exact ⟨newer ++ n, o, by simp, d⟩

theorem says_append (newer h : List Event) (k : Key) (p : Point) (b : Bool) (x : Says h k p b) :
    Says (newer ++ h) k p b := by
  obtain ⟨n, o, rfl, d⟩ := x
  exact ⟨newer ++ n, o, by simp, d⟩

/-- A value of yes stays yes or becomes a conflict. -/
def Value.Keeps (x y : Value) : Prop := (x = .yes → y = .yes ∨ y = .conflict) ∧
  (x = .no → y = .no ∨ y = .conflict) ∧ (x = .conflict → y = .conflict)

theorem Value.keeps_refl (x : Value) : x.Keeps x := by
  refine ⟨fun e => .inl e, fun e => .inl e, id⟩

theorem Value.keeps_both {x x' y y' : Value} (hx : x.Keeps x') (hy : y.Keeps y') :
    (x.both y).Keeps (x'.both y') := by
  obtain ⟨xy, xn, xc⟩ := hx
  obtain ⟨yy, yn, yc⟩ := hy
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp_all [Value.both, Value.Keeps]

theorem Value.keeps_negate {x y : Value} (h : x.Keeps y) : x.negate.Keeps y.negate := by
  obtain ⟨hy, hn, hc⟩ := h
  cases x <;> cases y <;> simp_all [Value.negate, Value.Keeps]

theorem Value.keeps_ofPair {y n y' n' : Bool} (hy : y = true → y' = true)
    (hn : n = true → n' = true) : (Value.ofPair y n).Keeps (Value.ofPair y' n') := by
  cases y <;> cases n <;> cases y' <;> cases n' <;> simp_all [Value.ofPair, Value.Keeps]

open Classical in
theorem keeps_value (newer h : List Event) (k : Key) (p : Point) :
    ((Evidence.read h k).values.read p).Keeps ((Evidence.read (newer ++ h) k).values.read p) := by
  simp only [Evidence.read, Values.read_ofFun]
  exact Value.keeps_ofPair (by simpa using says_append newer h k p true)
    (by simpa using says_append newer h k p false)

/-- A flag that was set stays set, so its definite value yes stays yes. -/
def Value.Yes (x y : Value) : Prop := x = .yes → y = .yes ∨ y = .conflict

theorem Value.yes_of_keeps {x y : Value} (h : x.Keeps y) : x.Yes y := h.1

theorem Value.yes_both {x x' y y' : Value} (hx : x.Yes x') (hy : y.Yes y') :
    (x.both y).Yes (x'.both y') := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp_all [Value.both, Value.Yes]

theorem Value.yes_ofFlag {b b' : Bool} (h : b = true → b' = true) :
    (Value.ofFlag b).Yes (Value.ofFlag b') := by
  cases b <;> cases b' <;> simp_all [Value.ofFlag, Value.Yes]

open Classical in
theorem yes_acted (newer h : List Event) (k : Key) :
    (Value.ofFlag (Evidence.read h k).acted).Yes
      (Value.ofFlag (Evidence.read (newer ++ h) k).acted) :=
  Value.yes_ofFlag (by simpa [Evidence.read] using acted_append newer h k)

open Classical in
theorem yes_raised (newer h : List Event) (k : Key) :
    (Value.ofFlag (Evidence.read h k).raised).Yes
      (Value.ofFlag (Evidence.read (newer ++ h) k).raised) :=
  Value.yes_ofFlag (by simpa [Evidence.read] using raised_append newer h k)

theorem yes_value (newer h : List Event) (k : Key) (p : Point) :
    ((Evidence.read h k).values.read p).Yes ((Evidence.read (newer ++ h) k).values.read p) :=
  (keeps_value newer h k p).1

theorem Value.yes_refl (x : Value) : x.Yes x := fun e => .inl e

/-- A scope of yes stays yes or becomes a conflict as the histories of the key and of the report
key grow. -/
theorem scope_yes (a : Airport) (f : Finding) (nk hk nr hr : List Event) (k r : Key) :
    (scope a f (Evidence.read hk k) (Evidence.read hr r)).Yes
      (scope a f (Evidence.read (nk ++ hk) k) (Evidence.read (nr ++ hr) r)) := by
  have v := yes_value nk hk k
  have w := yes_value nr hr r
  have d := yes_acted nk hk k
  have rs := yes_raised nk hk k
  have c := Value.yes_refl a.covered
  have g := Value.yes_refl a.designated
  have hk : (Evidence.read (nk ++ hk) k).key = (Evidence.read hk k).key := rfl
  cases f <;> simp only [scope, inspectionScope, noticeScope, elementScope, snowScope, hk] <;>
    (try split) <;>
    repeat' (first
      | exact Value.yes_refl _
      | exact d | exact rs | exact v .requires | exact v .dated | exact v .recipient
      | exact v .category | exact v .safety | exact v .available | exact v .insufficient
      | exact w .category | exact w .safety | exact w .available
      | apply Value.yes_both)

/-- A value of no stays no or becomes a conflict. -/
def Value.No (x y : Value) : Prop := x = .no → y = .no ∨ y = .conflict

theorem Value.no_refl (x : Value) : x.No x := fun e => .inl e

theorem Value.no_both {x x' y y' : Value} (hx : x.No x') (hy : y.No y') :
    (x.both y).No (x'.both y') := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp_all [Value.both, Value.No]

/-- A satisfaction of no stays no or becomes a conflict as the history grows. -/
theorem satisfaction_no (f : Finding) (newer h : List Event) (k : Key) :
    (satisfaction f (Evidence.read h k)).No (satisfaction f (Evidence.read (newer ++ h) k)) := by
  have v := fun p => (keeps_value newer h k p).2.1
  cases f <;> simp only [satisfaction] <;>
    repeat' (first
      | exact Value.no_refl _
      | exact v .content | exact v .retention | exact v .qualified | exact v .familiarity
      | exact v .emergency | exact v .notam | exact v .pedestrians | exact v .discrepancy
      | exact v .present | exact v .channel | exact v .removal | exact v .placement
      | exact v .materials | exact v .commencement
      | apply Value.no_both)

/-! ## The meaning of the grades -/

theorem dutyGrade_iff (s : Value) (e : Evidence) :
    (dutyGrade s e = .inconsistent ↔ s = .conflict) ∧
    (dutyGrade s e = .failed ↔ s = .yes ∧ e.missed = true) ∧
    (dutyGrade s e = .pending ↔ s = .yes ∧ e.missed = false ∧ e.due = true) ∧
    (dutyGrade s e = .unknown ↔ s = .unknown ∧ (e.missed = true ∨ e.due = true)) ∧
    (dutyGrade s e = .met ↔
      s = .no ∨ ((s = .yes ∨ s = .unknown) ∧ e.missed = false ∧ e.due = false)) := by
  unfold dutyGrade
  cases s <;> cases e.missed <;> cases e.due <;> simp

theorem standardGrade_iff (s v : Value) (w : Bool) :
    (standardGrade s v w = .inconsistent ↔ s = .conflict ∨ v = .conflict) ∧
    (standardGrade s v w = .failed ↔ s = .yes ∧ v = .no) ∧
    (standardGrade s v w = .pending ↔ s = .yes ∧ v = .unknown ∧ w = true) ∧
    (standardGrade s v w = .unknown ↔
      (s = .yes ∧ v = .unknown ∧ w = false) ∨ (s = .unknown ∧ (v = .unknown ∨ v = .no))) ∧
    (standardGrade s v w = .met ↔
      s ≠ .conflict ∧ v ≠ .conflict ∧ (s = .no ∨ v = .yes)) := by
  cases s <;> cases v <;> cases w <;> simp [standardGrade]

open Classical in
theorem read_flags (h : List Event) (k : Key) :
    ((Evidence.read h k).raised = true ↔ Raised h k) ∧
    ((Evidence.read h k).due = true ↔ Due h k) ∧
    ((Evidence.read h k).missed = true ↔ Missed h k) ∧
    ((Evidence.read h k).acted = true ↔ Acted h k) := by
  simp [Evidence.read]

open Classical in
theorem irregular_flag (h : List Event) (k : Key) :
    (Evidence.of h k).irregular = true ↔ Irregular h k := by
  simp [Evidence.of]

/-- The flags of a regular key: raised, due, missed, and acted exactly when the history
predicates hold. -/
theorem of_flags (h : List Event) (k : Key) (n : ¬ Irregular h k) :
    ((Evidence.of h k).raised = true ↔ Raised h k) ∧ ((Evidence.of h k).due = true ↔ Due h k) ∧
    ((Evidence.of h k).missed = true ↔ Missed h k) ∧
    ((Evidence.of h k).acted = true ↔ Acted h k) := by
  rw [of_regular h k n]
  exact read_flags h k

open Classical in
/-- The value of a point of a regular key: yes exactly when only true was judged, no exactly when
only false was, conflict when both were, and unknown when neither was. -/
theorem of_value (h : List Event) (k : Key) (p : Point) (n : ¬ Irregular h k) :
    ((Evidence.of h k).values.read p = .yes ↔ Says h k p true ∧ ¬ Says h k p false) ∧
    ((Evidence.of h k).values.read p = .no ↔ ¬ Says h k p true ∧ Says h k p false) ∧
    ((Evidence.of h k).values.read p = .conflict ↔ Says h k p true ∧ Says h k p false) ∧
    ((Evidence.of h k).values.read p = .unknown ↔ ¬ Says h k p true ∧ ¬ Says h k p false) := by
  rw [of_regular h k n]
  simp only [Evidence.read, Values.read_ofFun]
  by_cases y : Says h k p true <;> by_cases n : Says h k p false <;> simp [Value.ofPair, y, n]

open Classical in
/-- The evidence of an irregular key is the evidence read from the history before the first event
that broke the rule of one trigger, which is regular. -/
theorem frozen (h : List Event) (k : Key) (hi : Irregular h k) :
    Evidence.of h k = { Evidence.read (settled k h) k with irregular := true } ∧
      (∃ newer f, h = newer ++ f :: settled k h ∧ Breaks k (settled k h) f) ∧
      ¬ Irregular (settled k h) k := by
  refine ⟨?_, settled_irregular k h hi, settled_clean k h⟩
  simp only [Evidence.of, decide_eq_true hi]

theorem baseGrade_of (a : Airport) (f : Finding) (h : List Event) (k r : Key) :
    baseGrade a f (Evidence.of h k) (Evidence.of h r) =
      baseGrade a f (Evidence.read (settled k h) k) (Evidence.read (settled r h) r) := rfl

theorem grade_regular (a : Airport) (f : Finding) (e r : Evidence) (hi : e.irregular = false) :
    grade a f e r = baseGrade a f e r := by
  simp [grade, hi]

theorem grade_failed (a : Airport) (f : Finding) (e r : Evidence) :
    grade a f e r = .failed ↔ baseGrade a f e r = .failed := by
  unfold grade
  cases e.irregular <;> by_cases hb : baseGrade a f e r = .failed <;> simp [hb]

/-- A grade of an irregular key is failed when its evidence shows a failure and inconsistent
otherwise. -/
theorem irregular_grade (a : Airport) (f : Finding) (h : List Event) (k r : Key)
    (hi : Irregular h k) :
    Graded a f h k r = if baseGrade a f (Evidence.of h k) (Evidence.of h r) = .failed then .failed
      else .inconsistent := by
  have i : (Evidence.of h k).irregular = true := (irregular_flag h k).mpr hi
  unfold Graded grade
  rw [i]
  by_cases hb : baseGrade a f (Evidence.of h k) (Evidence.of h r) = .failed <;> simp [hb]

theorem irregular_false (h : List Event) (k : Key) (n : ¬ Irregular h k) :
    (Evidence.of h k).irregular = false := by
  cases i : (Evidence.of h k).irregular
  · rfl
  · exact absurd ((irregular_flag h k).mp i) n

/-- The grades of a duty of a key that is not irregular: inconsistent on a conflicting scope,
failed when it applies and lapsed while due, pending when it applies and is due, unknown when its
scope is unknown and it lapsed or is due, and met otherwise. -/
theorem duty_meaning (a : Airport) (f : Finding) (hd : f.duty = true) (h : List Event)
    (k r : Key) (n : ¬ Irregular h k) :
    let s := scope a f (Evidence.of h k) (Evidence.of h r)
    (Graded a f h k r = .inconsistent ↔ s = .conflict) ∧
    (Graded a f h k r = .failed ↔ s = .yes ∧ Missed h k) ∧
    (Graded a f h k r = .pending ↔ s = .yes ∧ ¬ Missed h k ∧ Due h k) ∧
    (Graded a f h k r = .unknown ↔ s = .unknown ∧ (Missed h k ∨ Due h k)) ∧
    (Graded a f h k r = .met ↔ s = .no ∨ ((s = .yes ∨ s = .unknown) ∧ ¬ Missed h k ∧
      ¬ Due h k)) := by
  intro s
  have t := dutyGrade_iff s (Evidence.of h k)
  obtain ⟨-, hdue, hmissed, -⟩ := of_flags h k n
  rw [Graded, grade_regular _ _ _ _ (irregular_false h k n)]
  simp only [baseGrade, hd, ite_true]
  rw [← hmissed, ← hdue]
  simp only [Bool.not_eq_true] at t ⊢
  exact t

/-- The grades of a standard of a key that is not irregular: inconsistent on a conflicting scope
or satisfaction, failed when it applies and is judged unsatisfied, pending when it is an execution
of snow and ice control that applies, has no judgment, and whose event is due, unknown when it
applies or may apply and its satisfaction is not otherwise established, and met otherwise. -/
theorem standard_meaning (a : Airport) (f : Finding) (hd : f.duty = false) (h : List Event)
    (k r : Key) (n : ¬ Irregular h k) :
    let s := scope a f (Evidence.of h k) (Evidence.of h r)
    let v := satisfaction f (Evidence.of h k)
    (Graded a f h k r = .inconsistent ↔ s = .conflict ∨ v = .conflict) ∧
    (Graded a f h k r = .failed ↔ s = .yes ∧ v = .no) ∧
    (Graded a f h k r = .pending ↔ s = .yes ∧ v = .unknown ∧ f.execution = true ∧ Due h k) ∧
    (Graded a f h k r = .unknown ↔ (s = .yes ∧ v = .unknown ∧ ¬ (f.execution = true ∧ Due h k)) ∨
      (s = .unknown ∧ (v = .unknown ∨ v = .no))) ∧
    (Graded a f h k r = .met ↔ s ≠ .conflict ∧ v ≠ .conflict ∧ (s = .no ∨ v = .yes)) := by
  intro s v
  have t := standardGrade_iff s v (f.execution && (Evidence.of h k).due)
  have hdue := (of_flags h k n).2.1
  rw [Graded, grade_regular _ _ _ _ (irregular_false h k n)]
  simp only [baseGrade, hd, Bool.false_eq_true, ite_false]
  rw [Bool.and_eq_true, hdue] at t
  simp only [Bool.and_eq_false_iff] at t
  refine ⟨t.1, t.2.1, t.2.2.1, ?_, t.2.2.2.2⟩
  rw [t.2.2.2.1]
  have e : ((Evidence.of h k).due = false) ↔ ¬ Due h k := by rw [← hdue]; simp
  cases hf : f.execution <;> simp [e]

/-- A grade of failed never becomes met: a later discharge, record, judgment, or trigger leaves it
failed or makes it inconsistent. -/
theorem failed_persists (a : Airport) (f : Finding) (newer h : List Event) (k r : Key)
    (hf : Graded a f h k r = .failed) :
    Graded a f (newer ++ h) k r = .failed ∨ Graded a f (newer ++ h) k r = .inconsistent := by
  have hb := (grade_failed _ _ _ _).mp hf
  obtain ⟨nk, ek⟩ := settled_append k h newer
  obtain ⟨nr, er⟩ := settled_append r h newer
  have sy := scope_yes a f nk (settled k h) nr (settled r h) k r
  have sn := satisfaction_no f nk (settled k h) k
  have base : baseGrade a f (Evidence.of (newer ++ h) k) (Evidence.of (newer ++ h) r) = .failed ∨
      baseGrade a f (Evidence.of (newer ++ h) k) (Evidence.of (newer ++ h) r) =
        .inconsistent := by
    rw [baseGrade_of, ek, er]
    rw [baseGrade_of] at hb
    unfold baseGrade at *
    cases hd : f.duty
    · simp only [hd, Bool.false_eq_true, ite_false] at hb ⊢
      obtain ⟨s1, s2⟩ := (standardGrade_iff _ _ _).2.1.mp hb
      rcases sy s1 with y | y <;> rcases sn s2 with n | n <;> simp [y, n, standardGrade]
    · simp only [hd, ite_true] at hb ⊢
      obtain ⟨s1, s2⟩ := (dutyGrade_iff _ _).2.1.mp hb
      have m : (Evidence.read (nk ++ settled k h) k).missed = true :=
        (read_flags _ k).2.2.1.mpr
          (missed_append nk _ k ((read_flags (settled k h) k).2.2.1.mp s2))
      rcases sy s1 with y | y <;> simp [y, m, dutyGrade]
  unfold Graded
  rcases base with b | b
  · exact .inl ((grade_failed _ _ _ _).mpr b)
  · right
    unfold grade
    rw [b]
    cases (Evidence.of (newer ++ h) k).irregular <;> simp

/-- A failed duty rests on a lapse of its own key while it was due and regular.  For a
dissemination or a notification, whether that lapse is a failure also depends on its condition's
evidence, which follows the condition's own history. -/
theorem failed_regular (a : Airport) (f : Finding) (hd : f.duty = true) (h : List Event)
    (k r : Key) (hf : Graded a f h k r = .failed) :
    ∃ newer older, h = newer ++ .lapse k :: older ∧ Due older k ∧ ¬ Irregular older k := by
  have hb := (grade_failed _ _ _ _).mp hf
  rw [baseGrade_of] at hb
  simp only [baseGrade, hd, ite_true] at hb
  obtain ⟨n, o, e, du⟩ := (read_flags (settled k h) k).2.2.1.mp ((dutyGrade_iff _ _).2.1.mp hb).2
  obtain ⟨m, hs⟩ := settled_suffix k h
  refine ⟨m ++ n, o, by rw [hs, e, List.append_assoc], du, fun io => settled_clean k h ?_⟩
  rw [e, show n ++ Event.lapse k :: o = (n ++ [.lapse k]) ++ o by simp]
  exact irregular_append _ o k io

/-- The criteria introduce no deadline: a duty fails only after a lapse of its own key. -/
theorem no_lapse (a : Airport) (f : Finding) (hd : f.duty = true) (h : List Event) (k r : Key)
    (n : Event.lapse k ∉ h) : Graded a f h k r ≠ .failed := by
  intro hf
  obtain ⟨newer, older, eq, -⟩ := failed_regular a f hd h k r hf
  exact n (eq ▸ List.mem_append_right _ List.mem_cons_self)

/-- A channel is never inferred: when a dissemination or notification applies and was done, its
channel is met only on a judgment that the channel was appropriate and authorized, with no
judgment against it. -/
theorem channel_judged (a : Airport) (h : List Event) (k r : Key)
    (hs : scope a .channel (Evidence.of h k) (Evidence.of h r) = .yes)
    (hm : Graded a .channel h k r = .met) :
    Says h k .channel true ∧ ¬ Says h k .channel false := by
  have hi : ¬ Irregular h k := fun x => by
    rw [irregular_grade a .channel h k r x] at hm
    split at hm <;> cases hm
  have t := ((standard_meaning a .channel rfl h k r hi).2.2.2.2).mp hm
  rw [hs] at t
  have v : satisfaction .channel (Evidence.of h k) = .yes := t.2.2.resolve_left nofun
  exact (of_value h k .channel hi).1.mp v

/-- The report key: a dissemination, its channel, and its record fit only with a condition of its
identifier and second identifier 0, and a notification, its channel, and its record only with
a contaminant or drift report with the corresponding trigger. -/
theorem fits_report (e r : Evidence) :
    (fits .dissemination e r = true ↔ e.key.kind = .notice ∧ e.key.answers r.key = true ∧
      (e.raised = true → r.raised = true)) ∧
    (fits .notification e r = true ↔ e.key.kind = .clearing ∧ e.key.answers r.key = true ∧
      (e.raised = true → r.raised = true)) ∧
    (fits .channel e r = true ↔ e.key.answers r.key = true ∧
      (e.raised = true → r.raised = true)) ∧
    (fits .disseminationRecord e r = true ↔ e.key.answers r.key = true ∧
      (e.raised = true → r.raised = true)) ∧
    (e.key.answers r.key = true ↔
      ((e.key.kind = .notice ∧ r.key.kind.reported = true) ∨
        (e.key.kind = .clearing ∧ (r.key.kind = .contaminant ∨ r.key.kind = .drift))) ∧
        r.key.id = e.key.id ∧
        r.key.other = 0) := by
  rcases e with ⟨ek, ev, er, ed, em, ea, ei⟩
  rcases r with ⟨rk, rv, rr, rd, rm, ra, ri⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals cases er <;> cases rr <;> simp [fits, reports, Key.answers, and_assoc] <;> grind

/-! ## Requirements over an inventory of keys -/

theorem Grade.worse_iff (g h : Grade) :
    (g.worse h = .failed ↔ g = .failed ∨ h = .failed) ∧
    (g.worse h = .inconsistent ↔ g ≠ .failed ∧ h ≠ .failed ∧
      (g = .inconsistent ∨ h = .inconsistent)) ∧
    (g.worse h = .met ↔ g = .met ∧ h = .met) := by
  cases g <;> cases h <;> simp [Grade.worse]

theorem Grade.worse_comm (g h : Grade) : g.worse h = h.worse g := by
  cases g <;> cases h <;> rfl

theorem Grade.worse_assoc (g h i : Grade) : (g.worse h).worse i = g.worse (h.worse i) := by
  cases g <;> cases h <;> cases i <;> rfl

theorem Key.answers_relayed (k r : Key) (h : k.answers r = true) : k.kind.relayed = true := by
  rcases k with ⟨kind, id, other⟩
  cases kind <;> simp_all [Key.answers, Kind.relayed]

/-- The report evidence matters only for a dissemination or notification key: for any other key,
whether a finding fits and its grade do not depend on it. -/
theorem report_free (a : Airport) (f : Finding) (e r r' : Evidence)
    (hk : e.key.kind.relayed = false) :
    fits f e r = fits f e r' ∧ (fits f e r = true → grade a f e r = grade a f e r') := by
  have rep : ∀ r, reports e r = false := fun r => by
    cases h : reports e r
    · rfl
    · simp only [reports, Bool.and_eq_true] at h
      rw [Key.answers_relayed _ _ h.1] at hk
      cases hk
  have n : e.key.kind ≠ .notice := fun x => by rw [x] at hk; cases hk
  have c : e.key.kind ≠ .clearing := fun x => by rw [x] at hk; cases hk
  constructor
  · cases f <;> simp [fits, rep]
  · intro hf
    cases f <;> first | rfl | simp [fits, rep] at hf

theorem Grade.worst_met (gs : List Grade) : Grade.worst gs = .met ↔ ∀ g ∈ gs, g = .met := by
  induction gs with
  | nil => simp [Grade.worst]
  | cons g gs ih =>
    simp only [Grade.worst, List.foldr_cons] at ih ⊢
    rw [(Grade.worse_iff _ _).2.2, ih, List.forall_mem_cons]

theorem Grade.worst_failed (gs : List Grade) : Grade.worst gs = .failed ↔ .failed ∈ gs := by
  induction gs with
  | nil => simp [Grade.worst]
  | cons g gs ih =>
    simp only [Grade.worst, List.foldr_cons] at ih ⊢
    rw [(Grade.worse_iff _ _).1, ih, List.mem_cons, eq_comm]

/-- A requirement's grade over an inventory of keys, each with a report key that fits, is met
exactly when every key in the inventory is met; when the inventory holds every key of the
requirement that has a trigger in the history, is irregular, or has no trigger by its kind, each
such key is met with a report key that fits.  Completeness is the premise `complete`; the grades
never assume it. -/
theorem inventory_met (a : Airport) (f : Finding) (h : List Event) (ks : List (Key × Key))
    (P : Key → Prop)
    (complete : ∀ k, P k → (Raised h k ∨ Irregular h k ∨ k.kind.standing = true) →
      ∃ r, (k, r) ∈ ks)
    (fit : ∀ p ∈ ks, fits f (Evidence.of h p.1) (Evidence.of h p.2) = true)
    (met : Grade.worst (ks.map fun p => Graded a f h p.1 p.2) = .met) :
    ∀ k, P k → (Raised h k ∨ Irregular h k ∨ k.kind.standing = true) →
      ∃ r, fits f (Evidence.of h k) (Evidence.of h r) = true ∧ Graded a f h k r = .met := by
  intro k pk rk
  obtain ⟨r, mem⟩ := complete k pk rk
  exact ⟨r, fit _ mem, (Grade.worst_met _).mp met _ (List.mem_map.mpr ⟨(k, r), mem, rfl⟩)⟩

end Demos.ATC.Inspection
