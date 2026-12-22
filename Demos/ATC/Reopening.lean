module

public import Demos.ATC.ReopeningSpec
public import Demos.ATC.ReopeningWords
public import Demos.ATC.ConditionsProof
public import Demos.ATC.FacilityPlan

@[expose] public section

/-! The word function meets `Answer` on every word.  The host's calls over a history of proposals
annotate it legally and uniquely, with state words that represent it.  The closure persists until a
forwarded reopening, the versions agree with the Conditions monitor, and a forwarded reopening makes
recovery and new evidence due there.  With the codes of FacilityPlan's calls on complete evidence
and the host's factor word, a reopening forwards exactly when the runway is closed, the version is
later, and every positive result holds.  With findings fused over interpretations of partial
evidence, a forwarded reopening has every positive result for the actual evidence. -/

namespace Demos.ATC.Reopening

open Demos.ATC.Issued (concat_induction)

def Reply.triple (r : Reply) : UInt64 × UInt64 × UInt64 := (r.code, r.closed, r.version)

/-! Words. -/

theorem within_iff (w lo hi : UInt64) : within w lo hi = true ↔ lo ≤ w ∧ w ≤ hi := by
  simp [within]

theorem newer_eq (v p : UInt64) : newer v p = max v p := by
  unfold newer
  show _ = if v ≤ p then p else v
  by_cases lt : v < p
  · simp only [lt, UInt64.le_of_lt lt, ↓reduceIte]
  · by_cases le : v ≤ p
    · simp only [lt, le, ↓reduceIte]
      exact UInt64.le_antisymm le (UInt64.not_lt.mp lt)
    · simp only [lt, le, ↓reduceIte]

theorem closed_cases {c : UInt64} (h : c ≤ 1) : c = 0 ∨ c = 1 := by
  rw [UInt64.le_iff_toNat_le] at h
  have : c.toNat = 0 ∨ c.toNat = 1 := by
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  rcases this with z | o
  · exact .inl (UInt64.toNat_inj.mp (z.trans rfl))
  · exact .inr (UInt64.toNat_inj.mp (o.trans rfl))

theorem kind_cases {k : UInt64} (lo : 1 ≤ k) (hi : k ≤ 4) : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  rw [UInt64.le_iff_toNat_le] at lo hi
  have : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 := by
    have : (1 : UInt64).toNat = 1 := rfl
    have : (4 : UInt64).toNat = 4 := rfl
    omega
  rcases this with e | e | e | e
  · exact .inl (UInt64.toNat_inj.mp (e.trans rfl))
  · exact .inr (.inl (UInt64.toNat_inj.mp (e.trans rfl)))
  · exact .inr (.inr (.inl (UInt64.toNat_inj.mp (e.trans rfl))))
  · exact .inr (.inr (.inr (UInt64.toNat_inj.mp (e.trans rfl))))

theorem valid_iff (c k a m s o w r f : UInt64) :
    valid c k a m s o w r f = true ↔
      c ≤ 1 ∧ 1 ≤ k ∧ k ≤ 4 ∧ ∀ x ∈ [a, m, s, o, w, r, f], 1 ≤ x ∧ x ≤ 5 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, within_iff, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hc, hk⟩, ha⟩, hm⟩, hs⟩, ho⟩, hw⟩, hr⟩, hf⟩
    exact ⟨hc, hk.1, hk.2, ha, hm, hs, ho, hw, hr, hf⟩
  · rintro ⟨hc, hk₁, hk₂, ha, hm, hs, ho, hw, hr, hf⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hc, hk₁, hk₂⟩, ha⟩, hm⟩, hs⟩, ho⟩, hw⟩, hr⟩, hf⟩

theorem reopens_iff (c v p a m s o w r f : UInt64) :
    reopens c v p a m s o w r f = true ↔
      c = 1 ∧ v < p ∧ ∀ x ∈ [a, m, s, o, w, r, f], x = 1 := by
  simp only [reopens, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hc, hv⟩, ha⟩, hm⟩, hs⟩, ho⟩, hw⟩, hr⟩, hf⟩
    exact ⟨hc, hv, ha, hm, hs, ho, hw, hr, hf⟩
  · rintro ⟨hc, hv, ha, hm, hs, ho, hw, hr, hf⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hc, hv⟩, ha⟩, hm⟩, hs⟩, ho⟩, hw⟩, hr⟩, hf⟩

/-- The reply of every call meets `Answer`. -/
theorem step_answer (c v k p a m s o w r f : UInt64) :
    Answer c v k p a m s o w r f (step c v k p a m s o w r f).triple := by
  unfold Answer
  refine ⟨fun bad => ?_, fun ok fwd => ?_, fun ok nf => ?_⟩
  · have g : valid c k a m s o w r f = false :=
      Bool.eq_false_iff.mpr fun t => bad ((valid_iff c k a m s o w r f).mp t)
    unfold step
    rw [g]
    rfl
  · have g := (valid_iff c k a m s o w r f).mpr ok
    obtain ⟨hc, hk₁, hk₂, -⟩ := ok
    rcases closed_cases hc with rfl | rfl <;> rcases kind_cases hk₁ hk₂ with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; simp at fwd; done)
      | (have t := (reopens_iff 1 v p a m s o w r f).mpr (by simpa using fwd)
         unfold step
         rw [g, t, newer_eq]
         rfl)
      | (unfold step
         rw [g, newer_eq]
         rfl)
  · have g := (valid_iff c k a m s o w r f).mpr ok
    obtain ⟨hc, hk₁, hk₂, -⟩ := ok
    rcases closed_cases hc with rfl | rfl <;> rcases kind_cases hk₁ hk₂ with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; simp at nf; done)
      | (have t : reopens _ v p a m s o w r f = false :=
           Bool.eq_false_iff.mpr fun t => nf (by
             have := (reopens_iff _ v p a m s o w r f).mp t
             exact .inr (.inr (.inr ⟨rfl, this⟩)))
         unfold step
         rw [g, t]
         rfl)
      | (unfold step
         rw [g]
         rfl)

/-- `Answer` determines the reply. -/
theorem answer_unique {c v k p a m s o w r f : UInt64} {out : UInt64 × UInt64 × UInt64}
    (ans : Answer c v k p a m s o w r f out) : out = (step c v k p a m s o w r f).triple := by
  have it := step_answer c v k p a m s o w r f
  unfold Answer at ans it
  by_cases ok : c ≤ 1 ∧ 1 ≤ k ∧ k ≤ 4 ∧ ∀ x ∈ [a, m, s, o, w, r, f], 1 ≤ x ∧ x ≤ 5
  · by_cases fwd : k = 1 ∨ k = 2 ∨ (k = 3 ∧ c = 0) ∨
        (k = 4 ∧ c = 1 ∧ v < p ∧ ∀ x ∈ [a, m, s, o, w, r, f], x = 1)
    · rw [ans.2.1 ok fwd, it.2.1 ok fwd]
    · rw [ans.2.2 ok fwd, it.2.2 ok fwd]
  · rw [ans.1 ok, it.1 ok]

/-! Proposals. -/

theorem Finding.word_valid (x : Finding) : 1 ≤ x.word ∧ x.word ≤ 5 := by cases x <;> decide

theorem Finding.word_one (x : Finding) : x.word = 1 ↔ x = .met := by cases x <;> decide

theorem Decision.word_one (d : Decision) : d.word = 1 ↔ d = .forward := by cases d <;> decide

/-- The call on the state words `c` and `v` and the words of the proposal `p`. -/
def apply (c v : UInt64) (p : Proposal) : Reply :=
  step c v p.kind.word p.version p.findings.authority.word p.findings.matching.word
    p.findings.selector.word p.findings.coordination.word p.findings.wind.word
    p.findings.procedures.word p.findings.factors.word

theorem endorsed_iff (f : Findings Finding) :
    (∀ x ∈ [f.authority.word, f.matching.word, f.selector.word, f.coordination.word,
      f.wind.word, f.procedures.word, f.factors.word], x = 1) ↔ f.Endorsed := by
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq,
    Finding.word_one, Findings.Endorsed]

/-! Lists. -/

theorem split_concat {α : Type} {l : List α} {e : α} {P : List α → α → List α → Prop} :
    (∃ b x a, l ++ [e] = b ++ x :: a ∧ P b x a) ↔
      (∃ b x a, l = b ++ x :: a ∧ P b x (a ++ [e])) ∨ P l e [] := by
  constructor
  · rintro ⟨b, x, a, eq, p⟩
    obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat a
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr p
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl ⟨b, x, a', rfl, p⟩
  · rintro (⟨b, x, a, rfl, p⟩ | p)
    · exact ⟨b, x, a ++ [e], by simp, p⟩
    · exact ⟨l, e, [], rfl, p⟩

/-! The history. -/

theorem closed_concat (h : List Entry) (e : Entry) :
    Closed (h ++ [e]) ↔ e.1.kind = .closing ∨ (Closed h ∧ ¬ Reopened e) := by
  unfold Closed
  rw [split_concat (P := fun _ x a => x.1.kind = .closing ∧ ∀ y ∈ a, ¬ Reopened y)]
  simp only [List.forall_mem_append, List.mem_singleton, forall_eq, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, x, a, eq, k, rest, last⟩ | k)
    · exact .inr ⟨⟨b, x, a, eq, k, rest⟩, last⟩
    · exact .inl k
  · rintro (k | ⟨⟨b, x, a, eq, k, rest⟩, last⟩)
    · exact .inr k
    · exact .inl ⟨b, x, a, eq, k, rest, last⟩

theorem annotated_nil : Annotated [] := by
  intro before e after eq
  simp at eq

theorem annotated_concat (h : List Entry) (e : Entry) :
    Annotated (h ++ [e]) ↔ Annotated h ∧ Legal h e.1 e.2 := by
  constructor
  · intro ann
    refine ⟨fun b x a eq => ann b x (a ++ [e]) (by rw [eq]; simp), ann h e [] rfl⟩
  · rintro ⟨ann, legal⟩ b x a eq
    obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat a
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact legal
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact ann b x a' rfl

/-- Every prefix of an annotated history is annotated. -/
theorem Annotated.prefix {h t : List Entry} (ann : Annotated (h ++ t)) : Annotated h :=
  fun b x a eq => ann b x (a ++ t) (by rw [eq]; simp)

/-- One decision is legal for each proposal after each history. -/
theorem legal_unique {h : List Entry} {p : Proposal} {d d' : Decision} (l : Legal h p d)
    (l' : Legal h p d') : d = d' := by
  unfold Legal at l l'
  cases k : p.kind <;> simp only [k] at l l' <;> cases d <;> cases d' <;> simp_all

/-- Two annotated histories of the same proposals are equal. -/
theorem annotated_unique {h h' : List Entry} (ann : Annotated h) (ann' : Annotated h')
    (same : h.map Prod.fst = h'.map Prod.fst) : h = h' := by
  induction h using concat_induction generalizing h' with
  | nil =>
    simp only [List.map_nil] at same
    exact (List.map_eq_nil_iff.mp same.symm).symm
  | concat h e ih =>
    obtain rfl | ⟨h'', e', rfl⟩ : h' = [] ∨ ∃ h'' e', h' = h'' ++ [e'] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat h'
    · simp at same
    · simp only [List.map_append, List.map_cons, List.map_nil] at same
      obtain ⟨same, first⟩ := List.append_singleton_inj.mp same
      rw [annotated_concat] at ann ann'
      have eq := ih ann.1 ann'.1 same
      subst eq
      have := legal_unique ann.2 (first ▸ ann'.2)
      rw [show e = e' from Prod.ext first this]

theorem current_nil : Current [] 0 := ⟨by simp, .inl rfl⟩

theorem current_unique {h : List Entry} {v v' : UInt64} (cur : Current h v)
    (cur' : Current h v') : v = v' := by
  have le (a b : UInt64) (ca : Current h a) (cb : Current h b) : a ≤ b := by
    rcases ca.2 with zero | ⟨e, mem, fwd, eq⟩
    · rw [zero, UInt64.le_iff_toNat_le]
      exact Nat.zero_le _
    · rw [← eq]
      exact cb.1 e mem fwd
  exact UInt64.le_antisymm (le v v' cur cur') (le v' v cur' cur)

theorem current_forward {h : List Entry} {v : UInt64} (cur : Current h v) (p : Proposal) :
    Current (h ++ [(p, .forward)]) (newer v p.version) := by
  unfold newer
  by_cases lt : v < p.version
  · simp only [lt, ↓reduceIte]
    refine ⟨fun e mem fwd => ?_, .inr ⟨(p, .forward), by simp, rfl, rfl⟩⟩
    rcases List.mem_append.mp mem with m | m
    · exact UInt64.le_of_lt (UInt64.lt_of_le_of_lt (cur.1 e m fwd) lt)
    · rw [List.mem_singleton.mp m]
      exact UInt64.le_refl _
  · simp only [lt, ↓reduceIte]
    refine ⟨fun e mem fwd => ?_, ?_⟩
    · rcases List.mem_append.mp mem with m | m
      · exact cur.1 e m fwd
      · rw [List.mem_singleton.mp m]
        exact UInt64.not_lt.mp lt
    · rcases cur.2 with zero | ⟨e, mem, fwd, eq⟩
      · exact .inl zero
      · exact .inr ⟨e, List.mem_append_left _ mem, fwd, eq⟩

theorem current_withhold {h : List Entry} {v : UInt64} (cur : Current h v) (p : Proposal) :
    Current (h ++ [(p, .withhold)]) v := by
  refine ⟨fun e mem fwd => ?_, ?_⟩
  · rcases List.mem_append.mp mem with m | m
    · exact cur.1 e m fwd
    · rw [List.mem_singleton.mp m] at fwd
      cases fwd
  · rcases cur.2 with zero | ⟨e, mem, fwd, eq⟩
    · exact .inl zero
    · exact .inr ⟨e, List.mem_append_left _ mem, fwd, eq⟩

theorem later_iff {h : List Entry} {v : UInt64} (cur : Current h v) (w : UInt64) :
    Later h w ↔ v < w := by
  constructor
  · rintro ⟨pos, above⟩
    rcases cur.2 with zero | ⟨e, mem, fwd, eq⟩
    · rw [zero]
      exact pos
    · rw [← eq]
      exact above e mem fwd
  · intro lt
    refine ⟨?_, fun e mem fwd => UInt64.lt_of_le_of_lt (cur.1 e mem fwd) lt⟩
    rw [UInt64.lt_iff_toNat_lt] at lt ⊢
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt

theorem words_valid (f : Findings Finding) :
    ∀ x ∈ [f.authority.word, f.matching.word, f.selector.word, f.coordination.word, f.wind.word,
      f.procedures.word, f.factors.word], 1 ≤ x ∧ x ≤ 5 := by
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq]
  exact ⟨Finding.word_valid _, Finding.word_valid _, Finding.word_valid _, Finding.word_valid _,
    Finding.word_valid _, Finding.word_valid _, Finding.word_valid _⟩

theorem parts {r : Reply} {x y z : UInt64} (e : r.triple = (x, y, z)) :
    r.code = x ∧ r.closed = y ∧ r.version = z := by
  simp only [Reply.triple, Prod.mk.injEq] at e
  exact e

/-- The call on words that represent a history returns the code of the legal decision on the
proposal, and state words that represent the history with it. -/
theorem apply_legal {h : List Entry} {c v : UInt64} (rep : Represents h c v) (p : Proposal) :
    ∃ d, Legal h p d ∧ (apply c v p).code = d.word ∧
      Represents (h ++ [(p, d)]) (apply c v p).closed (apply c v p).version := by
  obtain ⟨hc, closed, cur⟩ := rep
  have ans : Answer c v p.kind.word p.version p.findings.authority.word
      p.findings.matching.word p.findings.selector.word p.findings.coordination.word
      p.findings.wind.word p.findings.procedures.word p.findings.factors.word
      (apply c v p).triple :=
    step_answer _ _ _ _ _ _ _ _ _ _ _
  have ok := And.intro hc (And.intro (show 1 ≤ p.kind.word by cases p.kind <;> decide)
    (And.intro (show p.kind.word ≤ 4 by cases p.kind <;> decide) (words_valid p.findings)))
  have fwd := ans.2.1 ok
  have wh := ans.2.2 ok
  have keep (d : Decision) (k : p.kind ≠ .closing) (r : ¬ Reopened (p, d)) :
      Closed (h ++ [(p, d)]) ↔ Closed h := by
    rw [closed_concat]
    simp only [k, r, not_false_eq_true, and_true, false_or]
  cases k : p.kind
  · obtain ⟨c₁, c₂, c₃⟩ := parts (fwd (by simp [k, Kind.word]))
    simp [k, Kind.word] at c₂
    refine ⟨.forward, by simp [Legal, k], c₁, ?_⟩
    rw [c₂, c₃, ← newer_eq]
    exact ⟨by decide, by simpa using (closed_concat _ _).mpr (.inl k), current_forward cur p⟩
  · obtain ⟨c₁, c₂, c₃⟩ := parts (fwd (by simp [k, Kind.word]))
    simp [k, Kind.word] at c₂
    refine ⟨.forward, by simp [Legal, k], c₁, ?_⟩
    rw [c₂, c₃, ← newer_eq]
    refine ⟨hc, ?_, current_forward cur p⟩
    rw [keep .forward (by simp [k]) (by simp [Reopened, k])]
    exact closed
  · rcases closed_cases hc with rfl | rfl
    · obtain ⟨c₁, c₂, c₃⟩ := parts (fwd (by simp [k, Kind.word]))
      simp [k, Kind.word] at c₂
      refine ⟨.forward, ?_, c₁, ?_⟩
      · simp only [Legal, k, true_iff]
        exact fun x => absurd (closed.mpr x) (by decide)
      rw [c₂, c₃, ← newer_eq]
      refine ⟨hc, ?_, current_forward cur p⟩
      rw [keep .forward (by simp [k]) (by simp [Reopened, k])]
      exact closed
    · obtain ⟨c₁, c₂, c₃⟩ := parts (wh (by simp [k, Kind.word]))
      refine ⟨.withhold, ?_, c₁, ?_⟩
      · unfold Legal
        rw [k]
        exact ⟨(fun x => nomatch x), fun x => absurd (closed.mp rfl) x⟩
      rw [c₂, c₃]
      refine ⟨hc, ?_, current_withhold cur p⟩
      rw [keep .withhold (by simp [k]) (by simp [Reopened])]
      exact closed
  · have later := later_iff cur p.version
    have endorsed := endorsed_iff p.findings
    by_cases go : c = 1 ∧ v < p.version ∧ p.findings.Endorsed
    · obtain ⟨c₁, c₂, c₃⟩ := parts (fwd (by
        rw [k]
        exact .inr (.inr (.inr ⟨rfl, go.1, go.2.1, endorsed.mpr go.2.2⟩))))
      simp [k, Kind.word] at c₂
      refine ⟨.forward, ?_, c₁, ?_⟩
      · simp only [Legal, k, true_iff]
        exact ⟨closed.mp go.1, later.mpr go.2.1, go.2.2⟩
      rw [c₂, c₃, ← newer_eq]
      refine ⟨by decide, ?_, current_forward cur p⟩
      rw [closed_concat]
      simp [k, Reopened]
    · obtain ⟨c₁, c₂, c₃⟩ := parts (wh (by
        rw [k]
        rintro (e | e | ⟨e, -⟩ | ⟨-, a, b, f⟩)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact go ⟨a, b, endorsed.mp f⟩))
      refine ⟨.withhold, ?_, c₁, ?_⟩
      · unfold Legal
        rw [k]
        exact ⟨(fun x => nomatch x), fun ⟨a, b, e⟩ => absurd ⟨closed.mpr a, later.mp b, e⟩ go⟩
      rw [c₂, c₃]
      refine ⟨hc, ?_, current_withhold cur p⟩
      rw [keep .withhold (by simp [k]) (by simp [Reopened])]
      exact closed

theorem represents_nil : Represents [] 0 0 :=
  ⟨by decide, ⟨(fun x => absurd x (by decide)), fun ⟨b, e, a, eq, _⟩ => by simp at eq⟩, current_nil⟩

theorem represents_unique {h : List Entry} {c v c' v' : UInt64} (rep : Represents h c v)
    (rep' : Represents h c' v') : c = c' ∧ v = v' := by
  refine ⟨?_, current_unique rep.2.2 rep'.2.2⟩
  rcases closed_cases rep.1 with rfl | rfl <;> rcases closed_cases rep'.1 with rfl | rfl
  · rfl
  · exact absurd (rep.2.1.mpr (rep'.2.1.mp rfl)) (by decide)
  · exact absurd (rep'.2.1.mpr (rep.2.1.mp rfl)) (by decide)
  · rfl

/-! The annotator. -/

/-- One call of the host: the proposal with the decision of the reply's code, and the reply's
state words. -/
def advance (s : List Entry × UInt64 × UInt64) (p : Proposal) : List Entry × UInt64 × UInt64 :=
  let r := apply s.2.1 s.2.2 p
  (s.1 ++ [(p, if r.code = 1 then .forward else .withhold)], r.closed, r.version)

/-- The host's calls from the empty state over the proposals in order. -/
def annotate (l : List Proposal) : List Entry × UInt64 × UInt64 := l.foldl advance ([], 0, 0)

/-- The annotation of every list of proposals meets `Annotated`, has the same proposals, and is
represented by the final state words. -/
theorem annotate_spec (l : List Proposal) :
    Annotated (annotate l).1 ∧ (annotate l).1.map Prod.fst = l ∧
      Represents (annotate l).1 (annotate l).2.1 (annotate l).2.2 := by
  induction l using concat_induction with
  | nil => exact ⟨annotated_nil, rfl, represents_nil⟩
  | concat l p ih =>
    obtain ⟨ann, same, rep⟩ := ih
    obtain ⟨d, legal, code, rep'⟩ := apply_legal rep p
    have dec : (if (apply (annotate l).2.1 (annotate l).2.2 p).code = 1 then Decision.forward
        else .withhold) = d := by
      rw [code]
      cases d <;> rfl
    have eq : annotate (l ++ [p]) = advance (annotate l) p := by
      simp [annotate, List.foldl_append]
    rw [eq]
    simp only [advance, dec]
    exact ⟨(annotated_concat _ _).mpr ⟨ann, legal⟩, by simp [same], rep'⟩

/-! Persistence of a closure. -/

/-- After a closing report, through any entries without a forwarded reopening, the runway is
closed after every prefix of those entries, and every active direction among them is withheld. -/
theorem closure_persists {h before after : List Entry} {e : Entry} (ann : Annotated h)
    (eq : h = before ++ e :: after) (closing : e.1.kind = .closing)
    (none : ∀ x ∈ after, ¬ Reopened x) :
    (∀ a₁ a₂, after = a₁ ++ a₂ → Closed (before ++ e :: a₁)) ∧
      ∀ x ∈ after, x.1.kind = .active → x.2 = .withhold := by
  refine ⟨fun a₁ a₂ split => ⟨before, e, a₁, rfl, closing, fun y m => none y (by
    rw [split]; exact List.mem_append_left _ m)⟩, fun x mem k => ?_⟩
  obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem mem
  have legal := ann (before ++ e :: a₁) x a₂ (by rw [eq]; simp)
  have closed : Closed (before ++ e :: a₁) :=
    ⟨before, e, a₁, rfl, closing, fun y m => none y (by simp [m])⟩
  unfold Legal at legal
  simp only [k] at legal
  cases d : x.2
  · exact absurd closed (legal.mp d)
  · rfl

/-- Between two forwarded reopenings there is a closing report. -/
theorem reopening_needs_closure {h before mid post : List Entry} {e e' : Entry}
    (ann : Annotated h) (eq : h = before ++ e :: mid ++ e' :: post) (first : Reopened e)
    (second : Reopened e') : ∃ x ∈ mid, x.1.kind = .closing := by
  have legal := ann (before ++ e :: mid) e' post eq
  unfold Legal at legal
  rw [second.1] at legal
  obtain ⟨b, x, a, split, closing, none⟩ := (legal.mp second.2).1
  rw [show before ++ e :: mid = (before ++ [e]) ++ mid by simp] at split
  rcases List.append_eq_append_iff.mp split with ⟨a', -, rest⟩ | ⟨c', eq', rest⟩
  · exact ⟨x, by rw [rest]; simp, closing⟩
  · obtain rfl | ⟨l, z, rfl⟩ : c' = [] ∨ ∃ l z, c' = l ++ [z] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat c'
    · rw [List.nil_append] at rest
      exact ⟨x, by rw [← rest]; simp, closing⟩
    · rw [← List.append_assoc] at eq'
      obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp eq'
      have mem : e ∈ x :: a := by rw [rest]; simp
      rcases List.mem_cons.mp mem with same | m
      · rw [same] at first
        rw [first.1] at closing
        cases closing
      · exact absurd first (none e m)

/-- A closure stays recorded across every entry other than a forwarded reopening, whatever its
kind and decision. -/
theorem closed_keeps {h : List Entry} (closed : Closed h) (e : Entry) (r : ¬ Reopened e) :
    Closed (h ++ [e]) :=
  (closed_concat h e).mpr (.inr ⟨closed, r⟩)

/-- An active direction, forwarded or withheld, never ends a closure. -/
theorem direction_keeps {h : List Entry} (closed : Closed h) (p : Proposal) (d : Decision)
    (active : p.kind = .active) : Closed (h ++ [(p, d)]) :=
  closed_keeps closed _ (fun r => by have := r.1; simp [active] at this)

/-- A withheld proposal keeps the closure and every version. -/
theorem withheld_keeps {h : List Entry} {c v : UInt64} (rep : Represents h c v) {p : Proposal}
    (legal : Legal h p .withhold) : Represents (h ++ [(p, .withhold)]) c v := by
  have k : p.kind ≠ .closing := fun k => by simp [Legal, k] at legal
  refine ⟨rep.1, ?_, current_withhold rep.2.2 p⟩
  rw [rep.2.1, closed_concat]
  simp [k, Reopened]

/-! Codes. -/

/-- Each code on every word, in both directions: 0 exactly for a malformed call, 1 exactly for a
valid call that forwards, and 2 exactly for a valid call that withholds. -/
theorem code_iff (c v k p a m s o w r f : UInt64) :
    let valid := c ≤ 1 ∧ 1 ≤ k ∧ k ≤ 4 ∧ ∀ x ∈ [a, m, s, o, w, r, f], 1 ≤ x ∧ x ≤ 5
    let forward := k = 1 ∨ k = 2 ∨ (k = 3 ∧ c = 0) ∨
      (k = 4 ∧ c = 1 ∧ v < p ∧ ∀ x ∈ [a, m, s, o, w, r, f], x = 1)
    ((step c v k p a m s o w r f).code = 0 ↔ ¬ valid) ∧
    ((step c v k p a m s o w r f).code = 1 ↔ valid ∧ forward) ∧
    ((step c v k p a m s o w r f).code = 2 ↔ valid ∧ ¬ forward) := by
  intro valid forward
  have ans := step_answer c v k p a m s o w r f
  unfold Answer at ans
  by_cases ok : valid
  · by_cases fw : forward
    · have e := (parts (ans.2.1 ok fw)).1
      rw [e]
      exact ⟨⟨fun z => absurd z (by decide), fun n => absurd ok n⟩, ⟨fun _ => ⟨ok, fw⟩,
        fun _ => rfl⟩, ⟨fun z => absurd z (by decide), fun ⟨_, n⟩ => absurd fw n⟩⟩
    · have e := (parts (ans.2.2 ok fw)).1
      rw [e]
      exact ⟨⟨fun z => absurd z (by decide), fun n => absurd ok n⟩, ⟨fun z => absurd z
        (by decide), fun ⟨_, x⟩ => absurd x fw⟩, ⟨fun _ => ⟨ok, fw⟩, fun _ => rfl⟩⟩
  · have e := (parts (ans.1 ok)).1
    rw [e]
    exact ⟨⟨fun _ => ok, fun _ => rfl⟩, ⟨fun z => absurd z (by decide), fun ⟨x, _⟩ => absurd x ok⟩,
      ⟨fun z => absurd z (by decide), fun ⟨x, _⟩ => absurd x ok⟩⟩

/-- A reopening call forwards exactly when the closure word is 1, the proposed version exceeds
the current one, and every finding word is 1. -/
theorem reopening_code (c v p a m s o w r f : UInt64) :
    (step c v 4 p a m s o w r f).code = 1 ↔ c = 1 ∧ v < p ∧ ∀ x ∈ [a, m, s, o, w, r, f], x = 1 := by
  rw [(code_iff c v 4 p a m s o w r f).2.1]
  constructor
  · rintro ⟨-, e | e | ⟨e, -⟩ | ⟨-, go⟩⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact go
  · rintro ⟨hc, hv, all⟩
    refine ⟨⟨by rw [hc]; decide, by decide, by decide, fun x m => ?_⟩, .inr (.inr (.inr
      ⟨rfl, hc, hv, all⟩))⟩
    rw [all x m]
    decide

/-- A forwarded call returns the greater of the two versions, the version that a change of the
Conditions monitor sets on a condition at the current version, and a forwarded reopening leaves
that condition unrecovered. -/
theorem forward_condition (cs : Conditions.CondState) (c k p a m s o w r f : UInt64)
    (code : (step c cs.version k p a m s o w r f).code = 1) :
    (cs.change p).version = (step c cs.version k p a m s o w r f).version ∧
      (k = 4 → (cs.change p).recovered = false) := by
  have ans := step_answer c cs.version k p a m s o w r f
  obtain ⟨ok, fw⟩ := ((code_iff c cs.version k p a m s o w r f).2.1).mp code
  have ver := (parts (ans.2.1 ok fw)).2.2
  rw [ver, ← newer_eq]
  unfold Conditions.CondState.change newer
  refine ⟨by split <;> rfl, fun four => ?_⟩
  rcases fw with e | e | ⟨e, -⟩ | ⟨-, -, lt, -⟩
  · rw [four] at e; exact absurd e (by decide)
  · rw [four] at e; exact absurd e (by decide)
  · rw [four] at e; exact absurd e (by decide)
  · simp only [lt, ↓reduceIte]

/-! Conditions. -/

section Conditions

variable {κ : Type} [DecidableEq κ]

theorem carries_nil (c : κ) : Carries ([] : List (Conditions.Event κ)) c [] := rfl

/-- The version of the Conditions monitor is the current version of the history that it
carries. -/
theorem carries_current {hc : List (Conditions.Event κ)} {c : κ} {h : List Entry}
    (carry : Carries hc c h) : Current h (Conditions.version hc c) := by
  unfold Carries at carry
  refine ⟨fun e mem fwd => ?_, ?_⟩
  · show e.1.version ≤ Conditions.greatest (Conditions.changesOf c hc)
    apply Conditions.le_greatest
    rw [carry]
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem, by simp [fwd]⟩, rfl⟩
  · by_cases zero : Conditions.version hc c = 0
    · exact .inl zero
    · have mem := Conditions.greatest_mem zero
      show _ ∨ ∃ e ∈ h, e.2 = .forward ∧
        e.1.version = Conditions.greatest (Conditions.changesOf c hc)
      rw [carry] at mem ⊢
      obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
      have he := List.mem_filter.mp he
      exact .inr ⟨e, he.1, of_decide_eq_true he.2, eq⟩

/-- The host calls the Conditions monitor with the change at the proposal's version for a
forwarded proposal. -/
theorem carries_forward {hc : List (Conditions.Event κ)} {c : κ} {h : List Entry}
    (carry : Carries hc c h) (p : Proposal) :
    Carries (hc ++ [.change c p.version]) c (h ++ [(p, .forward)]) := by
  unfold Carries at *
  rw [Conditions.changesOf_concat, carry]
  simp

/-- A withheld proposal reaches no Conditions monitor. -/
theorem carries_withhold {hc : List (Conditions.Event κ)} {c : κ} {h : List Entry}
    (carry : Carries hc c h) (p : Proposal) : Carries hc c (h ++ [(p, .withhold)]) := by
  unfold Carries at *
  rw [carry]
  simp

/-- A recovery and every other event of the Conditions history leave the proposals as they
are. -/
theorem carries_other {hc : List (Conditions.Event κ)} {c : κ} {h : List Entry}
    (carry : Carries hc c h) {e : Conditions.Event κ} (other : ∀ w, e ≠ .change c w) :
    Carries (hc ++ [e]) c h := by
  unfold Carries at *
  rw [Conditions.changesOf_concat, carry]
  cases e with
  | change d w =>
    have : d ≠ c := fun eq => other w (by rw [eq])
    simp [this]
  | _ => simp

theorem changesOf_append (c : κ) (x y : List (Conditions.Event κ)) :
    Conditions.changesOf c (x ++ y) = Conditions.changesOf c x ++ Conditions.changesOf c y := by
  simp only [Conditions.changesOf, List.filterMap_append]

theorem changesOf_quiet {rest : List (Conditions.Event κ)} {c : κ}
    (quiet : ∀ w, Conditions.Event.change c w ∉ rest) : Conditions.changesOf c rest = [] := by
  rcases List.eq_nil_or_concat (Conditions.changesOf c rest) with e | ⟨l, w, e⟩
  · exact e
  · have : w ∈ Conditions.changesOf c rest := by rw [e]; simp
    exact absurd (Conditions.mem_changesOf.mp this) (quiet w)

/-- After a change that raises the version to `v`, and until the next change of the condition,
the version is `v` and the condition has recovered exactly when a recovery for `v` followed the
change. -/
theorem recovered_after {hc rest : List (Conditions.Event κ)} {c : κ} {v : UInt64}
    (up : Conditions.version hc c < v) (quiet : ∀ w, Conditions.Event.change c w ∉ rest) :
    Conditions.version (hc ++ .change c v :: rest) c = v ∧
      (Conditions.Recovered (hc ++ .change c v :: rest) c ↔
        Conditions.Event.recover c v ∈ rest) := by
  have ver : Conditions.version (hc ++ .change c v :: rest) c = v := by
    unfold Conditions.version
    rw [show hc ++ .change c v :: rest = (hc ++ [.change c v]) ++ rest by simp, changesOf_append,
      changesOf_quiet quiet, List.append_nil]
    show Conditions.version (hc ++ [.change c v]) c = v
    rw [Conditions.version_change]
    simp only [up, ↓reduceIte]
  have pos : v ≠ 0 := by
    intro zero
    rw [zero, UInt64.lt_iff_toNat_lt] at up
    exact absurd up (Nat.not_lt_zero _)
  refine ⟨ver, ?_⟩
  unfold Conditions.Recovered
  rw [ver]
  constructor
  · rintro (zero | ⟨before, after, eq, mem⟩)
    · exact absurd zero pos
    · rcases List.append_eq_append_iff.mp eq with ⟨a', rfl, rest'⟩ | ⟨c', rfl, -⟩
      · cases a' with
        | nil => cases rest'
        | cons x a'' =>
          obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp rest'
          simp
      · have := Conditions.le_version (h := before ++ c') (List.mem_append_left _ mem)
        exact absurd up (UInt64.not_lt.mpr this)
  · intro mem
    obtain ⟨b, a, rfl⟩ := List.append_of_mem mem
    exact .inr ⟨hc ++ .change c v :: b, a, by simp, by simp⟩

/-- A forwarded reopening: the Conditions monitor carries it, its version becomes the proposal's,
the condition is no longer disordered, and until the next change of the condition it has
recovered exactly when a recovery for that version follows the reopening.  A row of the
condition is met only by a report for that version that follows such a recovery. -/
theorem reopening_due {h : List Entry} {p : Proposal} {hc : List (Conditions.Event κ)} {c : κ}
    (ann : Annotated (h ++ [(p, .forward)])) (reopening : p.kind = .reopening)
    (carry : Carries hc c h) (rest : List (Conditions.Event κ))
    (quiet : ∀ w, Conditions.Event.change c w ∉ rest) :
    Carries (hc ++ .change c p.version :: rest) c (h ++ [(p, .forward)]) ∧
      Conditions.version (hc ++ .change c p.version :: rest) c = p.version ∧
      ¬ Conditions.Disordered (hc ++ .change c p.version :: rest) c ∧
      (Conditions.Recovered (hc ++ .change c p.version :: rest) c ↔
        Conditions.Event.recover c p.version ∈ rest) ∧
      ∀ ρ t, ρ.condition = c → Conditions.Met (hc ++ .change c p.version :: rest) ρ t →
        ∃ b r a, rest = b ++ .report ρ r :: a ∧ Conditions.Event.recover c p.version ∈ b ∧
          r.version = p.version := by
  have legal := ((annotated_concat _ _).mp ann).2
  unfold Legal at legal
  rw [reopening] at legal
  have up : Conditions.version hc c < p.version :=
    (later_iff (carries_current carry) p.version).mp (legal.mp rfl).2.1
  obtain ⟨ver, recovered⟩ := recovered_after up quiet
  refine ⟨?_, ver, ?_, recovered, ?_⟩
  · have := carries_forward carry p
    unfold Carries at this ⊢
    rw [← this, show hc ++ .change c p.version :: rest = (hc ++ [.change c p.version]) ++ rest by
      simp, changesOf_append, changesOf_quiet quiet, List.append_nil]
  · rintro ⟨before, w, after, eq, le, same⟩
    rcases List.append_eq_append_iff.mp eq with ⟨a', rfl, rest'⟩ | ⟨c', rfl, -⟩
    · cases a' with
      | nil =>
        obtain ⟨e, -⟩ := List.cons_eq_cons.mp rest'
        cases e
        simp only [List.append_nil] at le
        exact absurd up (UInt64.not_lt.mpr le)
      | cons x a'' =>
        obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp rest'
        exact quiet w (by simp)
    · have := Conditions.version_append before c' c
      rw [ver] at same
      rw [← same] at this
      exact absurd up (UInt64.not_lt.mpr this)
  · rintro ρ t row ⟨-, -, before, r, after, ⟨eq, -⟩, -, -, ⟨counts, rec, top⟩, -⟩
    rw [row] at counts rec top
    rw [ver] at top
    rcases List.append_eq_append_iff.mp eq with ⟨a', rfl, rest'⟩ | ⟨c', rfl, -⟩
    · cases a' with
      | nil => cases rest'
      | cons x a'' =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp rest'
        have quiet' : ∀ w, Conditions.Event.change c w ∉ a'' :=
          fun w m => quiet w (List.mem_append_left _ m)
        exact ⟨a'', r, after, rfl, (recovered_after up quiet').2.mp rec, top.symm⟩
    · have := Conditions.version_append before c' c
      rw [← counts, ← top] at this
      exact absurd up (UInt64.not_lt.mpr this)

/-- A closing report is forwarded and closes the runway also when its version does not exceed the
current one, and the Conditions monitor's condition is then disordered. -/
theorem late_closure {h : List Entry} {p : Proposal} {d : Decision}
    {hc : List (Conditions.Event κ)} {c : κ} (ann : Annotated (h ++ [(p, d)]))
    (closing : p.kind = .closing) (carry : Carries hc c h)
    (late : p.version ≤ Conditions.version hc c) :
    d = .forward ∧ Closed (h ++ [(p, d)]) ∧
      Carries (hc ++ [.change c p.version]) c (h ++ [(p, d)]) ∧
      Conditions.Disordered (hc ++ [.change c p.version]) c := by
  have legal := ((annotated_concat _ _).mp ann).2
  unfold Legal at legal
  rw [closing] at legal
  subst legal
  refine ⟨rfl, (closed_concat _ _).mpr (.inl closing), carries_forward carry p, hc, p.version, [],
    rfl, late, ?_⟩
  rw [Conditions.version_change]
  simp only [UInt64.not_lt.mpr late, ↓reduceIte]

end Conditions

/-! Evidence. -/

theorem authority_met (id : UInt64) (e : Evidence) :
    (FacilityPlan.authority id e.actor).a = 1 ↔ AuthorityResult e := by
  simp only [FacilityPlan.authority_spec, FacilityPlan.verdict_one, AuthorityResult]

theorem report_met (id airport runway version : UInt64) (e : Evidence) :
    (FacilityPlan.report id airport runway version 1 e.airport e.runway e.number e.action).a = 1 ↔
      ReportResult airport runway version e := by
  simp only [FacilityPlan.report_spec, FacilityPlan.verdict_one, ReportResult]
  constructor
  · rintro ⟨⟨-, w⟩, m⟩
    exact ⟨w, m⟩
  · rintro ⟨w, m⟩
    exact ⟨⟨by decide, w⟩, m⟩

theorem selector_met (id : UInt64) (e : Evidence) :
    (FacilityPlan.selection id e.selector e.delegation e.affected e.coordinated e.competing
      e.windFirst e.compliant).a = 1 ↔ SelectorResult e := by
  simp only [FacilityPlan.selection_spec, FacilityPlan.verdict_one, SelectorResult, SelectionWords]

theorem coordination_met (id : UInt64) (e : Evidence) :
    (FacilityPlan.selection id e.selector e.delegation e.affected e.coordinated e.competing
      e.windFirst e.compliant).b = 1 ↔ CoordinationResult e := by
  simp only [FacilityPlan.selection_spec, FacilityPlan.verdict_one, CoordinationResult,
    SelectionWords]

theorem wind_met (id : UInt64) (e : Evidence) :
    (FacilityPlan.selection id e.selector e.delegation e.affected e.coordinated e.competing
      e.windFirst e.compliant).c = 1 ↔ WindResult e := by
  simp only [FacilityPlan.selection_spec, FacilityPlan.verdict_one, WindResult, SelectionWords]

theorem procedures_met (id : UInt64) (e : Evidence) :
    (FacilityPlan.selection id e.selector e.delegation e.affected e.coordinated e.competing
      e.windFirst e.compliant).d = 1 ↔ ProceduresResult e := by
  simp only [FacilityPlan.selection_spec, FacilityPlan.verdict_one, ProceduresResult,
    SelectionWords]

theorem factors_met (e : Evidence) :
    (e.factors.all fun x => (FacilityPlan.factor x.1 x.2.1 x.2.2.1 x.2.2.2).a == 1) = true ↔
      FactorsResult e := by
  rw [List.all_eq_true]
  simp only [beq_iff_eq]
  exact FacilityPlan.factors_iff e.factors

/-- The host's factor word for complete evidence: 0 when a supplied factor call returns 0 (a
malformed call), 1 when every supplied factor call returns 1, and 2 otherwise. -/
def factorsWord (e : Evidence) : UInt64 :=
  if e.factors.any fun x => (FacilityPlan.factor x.1 x.2.1 x.2.2.1 x.2.2.2).a == 0 then 0
  else if e.factors.all fun x => (FacilityPlan.factor x.1 x.2.1 x.2.2.1 x.2.2.2).a == 1 then 1
  else 2

theorem factorsWord_met (e : Evidence) : factorsWord e = 1 ↔ FactorsResult e := by
  rw [← factors_met]
  unfold factorsWord
  split
  · rename_i zero
    refine ⟨fun h => absurd h (by decide), fun all => ?_⟩
    obtain ⟨x, mem, z⟩ := List.any_eq_true.mp zero
    have one := List.all_eq_true.mp all x mem
    simp only [beq_iff_eq] at z one
    rw [z] at one
    exact absurd one (by decide)
  · split
    · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
    · exact ⟨fun z => absurd z (by decide), fun t => absurd t ‹_›⟩

/-- Complete evidence: a reopening of `airport` and `runway` at `version`, with the codes of
FacilityPlan's `authority` and `report` calls and of the four findings of its `selection` call,
and the factor word, forwards exactly when the runway is closed, `version` exceeds the current
version, and every positive result holds.  The calls' identity word `i` is arbitrary. -/
theorem opening_iff (c v i airport runway version : UInt64) (e : Evidence) :
    (step c v 4 version (FacilityPlan.authority i e.actor).a
        (FacilityPlan.report i airport runway version 1 e.airport e.runway e.number e.action).a
        (FacilityPlan.selection i e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).a
        (FacilityPlan.selection i e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).b
        (FacilityPlan.selection i e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).c
        (FacilityPlan.selection i e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).d
        (factorsWord e)).code = 1 ↔
      c = 1 ∧ v < version ∧ Positive airport runway version e := by
  rw [reopening_code]
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq]
  rw [authority_met, report_met, selector_met, coordination_met, wind_met, procedures_met,
    factorsWord_met]
  exact Iff.rfl

/-- Partial evidence: when the host fuses every finding over a set of interpretations that holds
the actual evidence, a reopening forwards exactly when the runway is closed, `version` exceeds the
current version, and every interpretation has every positive result. -/
theorem fused_iff (c v airport runway version : UInt64) (S : Evidence → Prop) (actual : Evidence)
    (f : Findings UInt64) (fused : FusedFindings S actual airport runway version f) :
    (step c v 4 version f.authority f.matching f.selector f.coordination f.wind f.procedures
        f.factors).code = 1 ↔
      c = 1 ∧ v < version ∧ ∀ e, S e → Positive airport runway version e := by
  obtain ⟨-, ha, hm, hs, ho, hw, hr, hf⟩ := fused
  rw [reopening_code]
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq]
  rw [ha.1, hm.1, hs.1, ho.1, hw.1, hr.1, hf.1]
  constructor
  · rintro ⟨c1, lt, a, m, s, o, w, r, f⟩
    exact ⟨c1, lt, fun e se => ⟨a e se, m e se, s e se, o e se, w e se, r e se, f e se⟩⟩
  · rintro ⟨c1, lt, all⟩
    exact ⟨c1, lt, fun e se => (all e se).1, fun e se => (all e se).2.1,
      fun e se => (all e se).2.2.1, fun e se => (all e se).2.2.2.1,
      fun e se => (all e se).2.2.2.2.1, fun e se => (all e se).2.2.2.2.2.1,
      fun e se => (all e se).2.2.2.2.2.2⟩

/-- A reopening forwarded on fused findings has every positive result for the actual evidence. -/
theorem fused_sound {c v airport runway version : UInt64} {S : Evidence → Prop}
    {actual : Evidence} {f : Findings UInt64}
    (fused : FusedFindings S actual airport runway version f)
    (code : (step c v 4 version f.authority f.matching f.selector f.coordination f.wind
      f.procedures f.factors).code = 1) : Positive airport runway version actual :=
  ((fused_iff c v airport runway version S actual f fused).mp code).2.2 actual fused.1

/-- A host whose set of interpretations `S'` holds every interpretation of `S` forwards a
reopening only when the host with `S` forwards it. -/
theorem fused_mono {c v airport runway version : UInt64} {S S' : Evidence → Prop}
    {actual : Evidence} {f f' : Findings UInt64} (sub : ∀ e, S e → S' e)
    (fused : FusedFindings S actual airport runway version f)
    (fused' : FusedFindings S' actual airport runway version f')
    (code : (step c v 4 version f'.authority f'.matching f'.selector f'.coordination f'.wind
      f'.procedures f'.factors).code = 1) :
    (step c v 4 version f.authority f.matching f.selector f.coordination f.wind f.procedures
      f.factors).code = 1 := by
  obtain ⟨c1, lt, all⟩ := (fused_iff c v airport runway version S' actual f' fused').mp code
  exact (fused_iff c v airport runway version S actual f fused).mpr
    ⟨c1, lt, fun e se => all e (sub e se)⟩

end Demos.ATC.Reopening
