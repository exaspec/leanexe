module

public import Demos.ATC.ArrivalVerified
public import Demos.ATC.ArrivalCases
public import Verified.Call

@[expose] public section

/-! Calls of the compiled arrival checker, `atcArrival.wasm`.

`observe(key, state, subject, fact)`, entry 7, returns the next state and a reply.  `assess(state)`,
entry 9, returns the stage and the outcomes of (a), (b), (c), (g)(3), and their disjunction.  Both
keep the store and take and return only 64-bit words.  `Behavior` states the answer of every call
on arbitrary words: the refusal of invalid state words and tags, the unchanged state for another
key, and, for every history that the state word represents, the reply that `reply` specifies and
a returned state whose assessment is the one that `Reported` determines for the extended
history.  `Series` follows actual calls over any history of observations from the state word
0: each call takes the state that the previous call returned, its reply is the one `reply`
specifies, and an `assess` call before and after each observation returns the assessment that
`Reported` determines for the facts of the key so far.

The host binds each key to one arrival and one crossing visit at one point on one physical
runway, gives each member of a convoy its own key, keeps one state word per key starting at 0,
passes that key with each call, and delivers each observation of the arrival to every key bound
to it.  The host interprets each event as one tag, supplies them in the order of the events,
places the deadline first on an observed exact tie, evaluates each unresolved order as a separate
history, establishes the completeness of each record, and withholds endorsement on a refused
call, a malformed record, and every result other than met.  The module documentation of
`Demos.ATC.Arrival` and of the checker state these duties in full. -/

namespace Demos.ATC.Arrival

open Wasm LeanExe.Pipeline

/-- The words of an assessment in host order. -/
def Assessment := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def Assessment.words (r : Assessment) : List UInt64 := [r.1, r.2.1, r.2.2.1, r.2.2.2.1,
  r.2.2.2.2.1, r.2.2.2.2.2]

/-- Every run of `observe` with these words keeps the store and returns `out`. -/
def ObserveReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (key state subject fact : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 7 store ([key, state, subject, fact].map Value.i64).reverse
    fun final vs => final = store ∧ vs = ([out.1, out.2].map Value.i64).reverse

/-- Every run of `assess` with this word keeps the store and returns `r`. -/
def AssessReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (state : UInt64) (r : Assessment) : Prop :=
  Runs false env mod 9 store [Value.i64 state]
    fun final vs => final = store ∧ vs = (r.words.map Value.i64).reverse

theorem observe_call (env : HostEnv Unit) (store : Store Unit) (key state subject fact : UInt64) :
    ObserveReturned compiled.module env store key state subject fact
      (observe key state subject fact) := by
  have h := compiled.observe.pure env store (key, state, subject, fact)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem assess_call (env : HostEnv Unit) (store : Store Unit) (state : UInt64) :
    AssessReturned compiled.module env store state (assess state) := by
  have h := compiled.assess.pure env store state
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "observe", 7), (0, "assess", 9),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "observe" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 2 .i64⟩ ∧
    mod.findExport "assess" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 1 .i64, List.replicate 6 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store key state subject fact,
      ObserveReturned mod env store key state subject fact (observe key state subject fact)) ∧
    ∀ env store state, AssessReturned mod env store state (assess state)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, observe_call, assess_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Every input word -/

/-- The words that `observe` refuses: a state word that no history reaches, or a tag outside
1 to 17. -/
def Refused (state fact : UInt64) : Prop := valid state = false ∨ fact = 0 ∨ 17 < fact

/-- The answer of `observe` to arbitrary words.  The reply is at most 4.  Reply 0 occurs exactly
on refused words and returns the state unchanged.  A valid call of another key returns the state
unchanged with reply 2.  A valid state stays valid.  Every unrefused call has a history and a
fact that its words represent.  For every such history and fact, the answer is the state that the
extended history reaches, with the reply that `reply` specifies, and the assessment of that state
is the one that `Reported` determines for the extended history. -/
def ObserveAnswer (key state subject fact : UInt64) (out : UInt64 × UInt64) : Prop :=
  out.2 ≤ 4 ∧
  (out.2 = 0 ↔ Refused state fact) ∧
  (Refused state fact → out.1 = state) ∧
  (¬Refused state fact → subject ≠ key → out = (state, 2)) ∧
  (valid state = true → valid out.1 = true) ∧
  (¬Refused state fact → ∃ (h : List Observation) (f : Fact),
    trace key (h.map Observation.words) = state ∧ tag f = fact) ∧
  ∀ (h : List Observation) (f : Fact), trace key (h.map Observation.words) = state →
    tag f = fact →
    out = (trace key ((h ++ [(⟨subject, f⟩ : Observation)]).map Observation.words),
      reply key (facts key h) ⟨subject, f⟩) ∧
    Reported (facts key (h ++ [⟨subject, f⟩])) (assess out.1)

/-- The answer of `assess` to an arbitrary word: six zeros for a state word that no history
reaches, and otherwise the assessment that `Reported` determines for every history of every key
that reaches the word, of which there is at least one. -/
def AssessAnswer (state : UInt64) (r : Assessment) : Prop :=
  (valid state = false → r = (0, 0, 0, 0, 0, 0)) ∧
  (valid state = true → ∀ k, ∃ h : List Observation, trace k (h.map Observation.words) = state) ∧
  ∀ (k : UInt64) (h : List Observation), trace k (h.map Observation.words) = state →
    Reported (facts k h) r

theorem observe_answer (key state subject fact : UInt64) :
    ObserveAnswer key state subject fact (observe key state subject fact) := by
  have lo_hi : ¬Refused state fact → valid state = true ∧ fact ≠ 0 ∧ fact ≤ 17 := by
    intro h
    simp only [Refused, not_or, Bool.not_eq_false] at h
    exact ⟨h.1, h.2.1, UInt64.not_lt.mp h.2.2⟩
  have refused : Refused state fact → observe key state subject fact = (state, 0) :=
    observe_invalid _ _ _ _
  refine ⟨?_, ⟨?_, fun r => by rw [refused r]⟩, fun r => by rw [refused r], ?_, ?_, ?_, ?_⟩
  · unfold observe
    split
    · simp
    split
    · simp
    simp only
    split
    · simp
    split <;> simp
  · intro z
    apply Classical.byContradiction
    intro r
    obtain ⟨v, lo, hi⟩ := lo_hi r
    have hi' : ¬17 < fact := UInt64.not_lt.mpr hi
    revert z
    unfold observe
    simp only [v, Bool.not_true, Bool.false_or, lo, decide_false, hi', Bool.false_eq_true,
      ite_false]
    repeat' split
    all_goals simp
  · intro r ne
    obtain ⟨v, lo, hi⟩ := lo_hi r
    exact observe_other v lo hi ne
  · exact fun v => valid_observe v _ _ _
  · intro r
    obtain ⟨v, lo, hi⟩ := lo_hi r
    obtain ⟨h, rep⟩ := (valid_iff key state).mp v
    obtain ⟨f, hf⟩ := tag_of_range lo hi
    exact ⟨h, f, rep, hf⟩
  · intro h f rep hf
    subst rep hf
    refine ⟨observe_trace key h ⟨subject, f⟩, ?_⟩
    rw [observe_trace key h ⟨subject, f⟩]
    exact assess_trace key _

theorem assess_answer (state : UInt64) : AssessAnswer state (assess state) := by
  refine ⟨assess_invalid, fun v k => (valid_iff k state).mp v, fun k h rep => ?_⟩
  rw [← rep]
  exact assess_trace k h

/-- Every call on arbitrary words keeps the store and returns the answer above. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ key state subject fact, ∃ out, ObserveReturned mod env store key state subject fact out ∧
      ObserveAnswer key state subject fact out) ∧
    ∀ state, ∃ r, AssessReturned mod env store state r ∧ AssessAnswer state r

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun key state subject fact => ⟨_, observe_call env store key state subject fact,
      observe_answer key state subject fact⟩,
    fun state => ⟨_, assess_call env store state, assess_answer state⟩⟩

/-! ## Calls over a history -/

/-- An `assess` call on the word `state` returns the assessment of the facts of `k` in `past`. -/
def Assessed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k state : UInt64)
    (past : List Observation) : Prop :=
  ∃ r, AssessReturned mod env store state r ∧ Reported (facts k past) r

/-- The calls of key `k` for the observations `rest`, after the observations `past` that left
the word `state`.  Each `observe` call takes the word that the previous call returned and
returns the reply that `reply` specifies, an observation of another key returns the state
unchanged, and an `assess` call before every observation and after the last returns the
assessment of the facts of `k` so far. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : UInt64) :
    UInt64 → List Observation → List Observation → Prop
  | state, past, [] => Assessed mod env store k state past
  | state, past, o :: rest =>
    Assessed mod env store k state past ∧
      ∃ out, ObserveReturned mod env store k state o.key (tag o.fact) out ∧
        out.2 = reply k (facts k past) o ∧ (o.key ≠ k → out.1 = state) ∧
        Calls mod env store k out.1 (past ++ [o]) rest

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (k : UInt64)
    (rest past : List Observation) (state : UInt64)
    (rep : trace k (past.map Observation.words) = state) :
    Calls compiled.module env store k state past rest := by
  have assessed : ∀ past state, trace k (past.map Observation.words) = state →
      Assessed compiled.module env store k state past := fun past state rep =>
    ⟨_, assess_call env store state, rep ▸ assess_trace k past⟩
  induction rest generalizing past state with
  | nil => exact assessed past state rep
  | cons o rest ih =>
    subst rep
    have step := observe_trace k past o
    refine ⟨assessed past _ rfl, _, observe_call env store k _ o.key (tag o.fact), ?_, ?_, ?_⟩
    · rw [step]
    · intro ne
      exact congrArg Prod.fst (observe_other (valid_trace k _) (tag_pos o.fact) (tag_le o.fact) ne)
    · exact ih (past ++ [o]) _ (by rw [step])

/-- Actual calls over every history of observations from the state word 0, with no bound on
its length. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : UInt64) (h : List Observation),
    Calls mod env store k 0 [] h

theorem series : Series compiled.module :=
  fun env store k h => calls_from env store k h [] 0 rfl

/-- Every sequence of call words whose tags lie in 1 to 17 is the sequence of some history. -/
theorem Series.ofWords {mod : Wasm.Module} (checked : Series mod) (env : HostEnv Unit)
    (store : Store Unit) (k : UInt64) (ws : List (UInt64 × UInt64))
    (range : ∀ w ∈ ws, w.2 ≠ 0 ∧ w.2 ≤ 17) :
    ∃ h : List Observation, ws = h.map Observation.words ∧ Calls mod env store k 0 [] h := by
  obtain ⟨h, rfl⟩ := words_of_tags ws range
  exact ⟨h, rfl, checked env store k h⟩

/-- A completed crossing, stage 3 or a met (a), in an assessment of the facts of `k` is a
completion observed under `k` itself. -/
theorem Reported.own_completion {k : UInt64} {h : List Observation} {r : Assessment}
    (rep : Reported (facts k h) r) (done : r.1 = 3 ∨ r.2.1 = 1) : ⟨k, .completion⟩ ∈ h := by
  have mem : Fact.completion ∈ facts k h := by
    rcases rep with ⟨_, eq⟩ | ⟨_, p, a, b, c, g, e, hp, ha, _, _, _, _, eq⟩
    · rw [eq] at done
      simp at done
    · rw [eq] at done
      rcases done with d | d
      · cases p <;> simp_all [Stage.code, Staged]
      · have : a = .met := code_inj (by simpa [Findings.code] using d)
        subst this
        exact occurs_mem ha
  simp only [facts, List.mem_filterMap] at mem
  obtain ⟨o, mem, eq⟩ := mem
  by_cases ok : o.key = k
  · simp only [ok, ite_true, Option.some.injEq] at eq
    rw [← ok, ← eq]
    exact mem
  · simp [ok] at eq

/-! ## Outcomes that actual runs reach -/

/-- Actual calls for the observations `rest` from the word `state`, each `observe` call taking the
word that the previous call returned, end with an `assess` call that returns `r`. -/
def EndsFrom (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : UInt64) :
    UInt64 → List Observation → Assessment → Prop
  | state, [], r => AssessReturned mod env store state r
  | state, o :: rest, r => ∃ out, ObserveReturned mod env store k state o.key (tag o.fact) out ∧
      EndsFrom mod env store k out.1 rest r

/-- From the word 0, the calls of key `k` for the history `h` end with an assessment `r`. -/
def Ends (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : UInt64)
    (h : List Observation) (r : Assessment) : Prop :=
  EndsFrom mod env store k 0 h r

/-- For every key and every history, the actual calls end with the assessment that the
reference evaluator of the specification gives. -/
def Endings (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : UInt64) (h : List Observation),
    Ends mod env store k h (reference (facts k h))

theorem ends_reference (env : HostEnv Unit) (store : Store Unit) (k : UInt64)
    (h : List Observation) : Ends compiled.module env store k h (reference (facts k h)) := by
  suffices ∀ past rest, EndsFrom compiled.module env store k
      (trace k (past.map Observation.words)) rest (reference (facts k (past ++ rest))) by
    have run := this [] h
    rw [List.nil_append] at run
    exact run
  intro past rest
  induction rest generalizing past with
  | nil =>
    simp only [List.append_nil, EndsFrom]
    rw [← assess_trace_eq]
    exact assess_call env store _
  | cons o rest ih =>
    refine ⟨_, observe_call env store k _ o.key (tag o.fact), ?_⟩
    rw [observe_trace]
    simpa using ih (past ++ [o])

theorem endings : Endings compiled.module := ends_reference

open Cases in
/-- Actual runs of a module with `Endings`, such as the compiled one, reach every stage and the
outcomes met, failed, and pending: the empty record awaits the marking crossing; an entry with the
threshold ahead and no antecedent leaves (a) and the disjunction pending; the dated record and a
stop on the runway fail every alternative; completion before the threshold meets (a); passage of
the point meets (b); a completed roll with a hold-short acknowledgment meets (c); the land and
hold short record meets (g)(3) while (a) is pending; and a repeated marking crossing is
malformed. -/
theorem Endings.reached {mod : Wasm.Module} (ends : Endings mod) (env : HostEnv Unit)
    (store : Store Unit) :
    Ends mod env store 1 [] (1, 3, 3, 3, 3, 3) ∧
    Ends mod env store 1 (one [.marking]) (2, 3, 2, 2, 2, 3) ∧
    Ends mod env store 1 (one dated) (2, 2, 2, 2, 2, 2) ∧
    Ends mod env store 1 (one stoppedOn) (2, 2, 2, 2, 2, 2) ∧
    Ends mod env store 1 (one completedFirst) (3, 1, 2, 2, 2, 1) ∧
    Ends mod env store 1 (one [.threshold, .passed, .marking]) (2, 2, 1, 2, 2, 1) ∧
    Ends mod env store 1 (one [.threshold, .rollout, .holdAck, .marking]) (2, 2, 2, 1, 2, 1) ∧
    Ends mod env store 1 (one [.lahsoAck, .beyond, .informed, .marking]) (2, 3, 2, 2, 1, 1) ∧
    Ends mod env store 1 (one [.marking, .marking]) (4, 0, 0, 0, 0, 0) := by
  have eval :
      (reference (facts 1 []) == (1, 3, 3, 3, 3, 3) &&
        reference (facts 1 (one [.marking])) == (2, 3, 2, 2, 2, 3) &&
        reference (facts 1 (one dated)) == (2, 2, 2, 2, 2, 2) &&
        reference (facts 1 (one stoppedOn)) == (2, 2, 2, 2, 2, 2) &&
        reference (facts 1 (one completedFirst)) == (3, 1, 2, 2, 2, 1) &&
        reference (facts 1 (one [.threshold, .passed, .marking])) == (2, 2, 1, 2, 2, 1) &&
        reference (facts 1 (one [.threshold, .rollout, .holdAck, .marking])) ==
          (2, 2, 2, 1, 2, 1) &&
        reference (facts 1 (one [.lahsoAck, .beyond, .informed, .marking])) ==
          (2, 3, 2, 2, 1, 1) &&
        reference (facts 1 (one [.marking, .marking])) == (4, 0, 0, 0, 0, 0)) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at eval
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ := eval
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e1]; exact ends env store 1 []
  · rw [← e2]; exact ends env store 1 _
  · rw [← e3]; exact ends env store 1 _
  · rw [← e4]; exact ends env store 1 _
  · rw [← e5]; exact ends env store 1 _
  · rw [← e6]; exact ends env store 1 _
  · rw [← e7]; exact ends env store 1 _
  · rw [← e8]; exact ends env store 1 _
  · rw [← e9]; exact ends env store 1 _

#print axioms observe_call
#print axioms assess_call
#print axioms interface
#print axioms behavior
#print axioms series
#print axioms Series.ofWords
#print axioms Reported.own_completion
#print axioms ends_reference
#print axioms endings
#print axioms Endings.reached

end Demos.ATC.Arrival
