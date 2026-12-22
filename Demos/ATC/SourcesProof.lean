module

public import Demos.ATC.Sources
public import Demos.ATC.CompositeProof

@[expose] public section

/-! The source checks against the specification, and the host over the compiled ledger calls.

* The finding keys keep the obligation's visit, operation, rule, and period, and distinct
  obligations or roles give distinct keys (`tagged_fields`, `tagged_inj`).
* The checks are, for each obligation in order, the aggregate value and then each designated
  mandatory source's value, both by `Composite.resolve`, followed by unknown for an uncertified or
  empty inventory (`checks_values`).  The aggregate value is `Aggregate` and a source's value is
  `Single` (`aggregate_iff`, `single_iff`).  A request is endorsed exactly when `SourcesMet` holds
  (`endorsed_iff`).
* Each finding is met, unknown for silence or explicit unknown reports, or inconsistent, as
  `aggregate_met_iff`, `aggregate_silent`, `aggregate_explicit_unknown`,
  `aggregate_inconsistent_iff`, and the `single_` theorems state.  The checks depend only on which
  reports are present (`checks_congr`), so repeated reports change nothing (`checks_duplicate`), and
  agreeing reports keep the value (`aggregate_of_agree`, `single_of_agree`).
* No substitution: a report of another source never enters a source's finding (`single_other`), a
  report of another key enters no finding of an obligation (`aggregate_other_key`,
  `single_other_key`, `checks_other_key`), a mandatory source without a report of the exact key
  withholds whatever the other reports say (`missing_withholds`), a report of a source that is
  mandatory for no obligation enters only the aggregates (`optional_only_aggregate`), and a silent
  source gives no observation (`silent_observations`).
* The host: after any console steps, the reports among the events are exactly the console's
  reports in order (`reports_run`), the records are the ledger's records, and the tables are the
  word run (`host_invariant`).  `sourcesSeries` connects every run to the actual WebAssembly calls
  through `Steps` and gives the exact grant and release criteria under `SourcesMet`.  The calls of
  the next proposal or reconciliation are among the calls that part (a) of `sourcesSeries` covers
  for the run extended by that step.  `propose_decision` and `reconcile_decision` state the
  decision that the host records at each step.  `sources_exclusion` states the exclusion of
  conflicting grants over the labelled history of every run, whose decisions are those of the
  compiled calls by `host_invariant`. -/

namespace Demos.ATC.Sources

open Demos.ATC.Ledger Demos.ATC.Ledger.Words Wasm LeanExe.Pipeline
open Demos.ATC.Composite (Obligation Inventory Reported resolve checksFor Seen HostState accepted
  resolve_iff reported_unique checks_endorsed_iff record_step accepted_iff propose_reply
  reconcile_reply
  storage_run_snoc)

variable {κ ν σ : Type}

/-! ## Finding keys -/

theorem tagged_fields (o : Obligation κ ν) (role : Role σ) :
    (o.tagged role).visit = o.visit ∧ (o.tagged role).operation = o.operation ∧
      (o.tagged role).rule = (o.rule, role) ∧ (o.tagged role).period = o.period :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tagged_inj {o o' : Obligation κ ν} {a b : Role σ} :
    o.tagged a = o'.tagged b ↔ o = o' ∧ a = b := by
  constructor
  · intro h
    obtain ⟨v, op, ru, p⟩ := o
    obtain ⟨v', op', ru', p'⟩ := o'
    simp only [Obligation.tagged, Obligation.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Membership -/

theorem mem_pooled {rs : List (Report κ ν σ)} {o : Obligation κ ν} {v : Result} :
    (o, v) ∈ pooled rs ↔ ∃ r ∈ rs, r.key = o ∧ r.result = v := by
  simp only [pooled, List.mem_map, Prod.mk.injEq]

theorem mem_fromSource [DecidableEq σ] {rs : List (Report κ ν σ)} {s : σ} {r : Report κ ν σ} :
    r ∈ fromSource s rs ↔ r ∈ rs ∧ r.source = s := by
  simp [fromSource]

theorem mem_observations {rs : List (Report κ ν σ)} {k : Obligation κ (ν × Role σ)} {v : Result} :
    (k, v) ∈ observations rs ↔
      ∃ r ∈ rs, (k = r.key.tagged .aggregate ∨ k = r.key.tagged (.source r.source)) ∧
        r.result = v := by
  simp only [observations, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨r, m, ⟨e, rv⟩ | ⟨e, rv⟩⟩
    · exact ⟨r, m, .inl e, rv.symm⟩
    · exact ⟨r, m, .inr e, rv.symm⟩
  · rintro ⟨r, m, e | e, rv⟩
    · exact ⟨r, m, .inl ⟨e, rv.symm⟩⟩
    · exact ⟨r, m, .inr ⟨e, rv.symm⟩⟩

theorem obs_aggregate {rs : List (Report κ ν σ)} {o : Obligation κ ν} {v : Result} :
    (o.tagged (.aggregate : Role σ), v) ∈ observations rs ↔ (o, v) ∈ pooled rs := by
  rw [mem_observations, mem_pooled]
  constructor
  · rintro ⟨r, m, e | e, rv⟩
    · exact ⟨r, m, (tagged_inj.mp e).1.symm, rv⟩
    · cases (tagged_inj.mp e).2
  · rintro ⟨r, m, rfl, rv⟩
    exact ⟨r, m, .inl rfl, rv⟩

theorem obs_source [DecidableEq σ] {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ}
    {v : Result} :
    (o.tagged (.source s), v) ∈ observations rs ↔ (o, v) ∈ pooled (fromSource s rs) := by
  rw [mem_observations, mem_pooled]
  constructor
  · rintro ⟨r, m, e | e, rv⟩
    · cases (tagged_inj.mp e).2
    · obtain ⟨ko, rs'⟩ := tagged_inj.mp e
      cases rs'
      exact ⟨r, mem_fromSource.mpr ⟨m, rfl⟩, ko.symm, rv⟩
  · rintro ⟨r, m, rfl, rv⟩
    obtain ⟨m', rfl⟩ := mem_fromSource.mp m
    exact ⟨r, m', .inr rfl, rv⟩

/-! ## Values -/

/-- `Reported` reads only membership: two judgment lists with the same results for two keys give
those keys the same values. -/
theorem reported_congr {ν' : Type} {js : List (Obligation κ ν × Result)}
    {js' : List (Obligation κ ν' × Result)}
    {o : Obligation κ ν} {o' : Obligation κ ν'} (same : ∀ v, (o, v) ∈ js ↔ (o', v) ∈ js')
    (v : Result) : Reported js o v ↔ Reported js' o' v := by
  simp only [Reported, same]

variable [DecidableEq κ] [DecidableEq ν]

theorem resolve_congr {ν' : Type} {js : List (Obligation κ ν × Result)}
    {js' : List (Obligation κ ν' × Result)}
    [DecidableEq ν'] {o : Obligation κ ν} {o' : Obligation κ ν'}
    (same : ∀ v, (o, v) ∈ js ↔ (o', v) ∈ js') : resolve js o = resolve js' o' :=
  ((resolve_iff js' o' _).mpr ((reported_congr same _).mp ((resolve_iff js o _).mp rfl))).symm

variable [DecidableEq σ]

/-- The aggregate check of an obligation is the `resolve` value of the reports of every source. -/
theorem resolve_aggregate (rs : List (Report κ ν σ)) (o : Obligation κ ν) :
    resolve (observations rs) (o.tagged .aggregate) = resolve (pooled rs) o :=
  resolve_congr fun _ => obs_aggregate

/-- The check of a source for an obligation is the `resolve` value of that source's reports. -/
theorem resolve_source (rs : List (Report κ ν σ)) (o : Obligation κ ν) (s : σ) :
    resolve (observations rs) (o.tagged (.source s)) = resolve (pooled (fromSource s rs)) o :=
  resolve_congr fun _ => obs_source

omit [DecidableEq σ] in
theorem aggregate_iff (rs : List (Report κ ν σ)) (o : Obligation κ ν) (v : Result) :
    resolve (pooled rs) o = v ↔ Aggregate rs o v :=
  resolve_iff _ o v

theorem single_iff (rs : List (Report κ ν σ)) (o : Obligation κ ν) (s : σ) (v : Result) :
    resolve (pooled (fromSource s rs)) o = v ↔ Single rs o s v :=
  resolve_iff _ o v

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] in
theorem encode_empty (inv : SourceInventory κ ν σ) :
    inv.encode.keys = [] ↔ inv.entries = [] := by
  rcases h : inv.entries with _ | ⟨e, es⟩ <;> simp [SourceInventory.encode, h]

/-- The checks of a request, in order: for each obligation, its aggregate value and then the value
of each designated mandatory source, followed by unknown when the inventory is uncertified or
empty. -/
theorem checks_values (inv : SourceInventory κ ν σ) (rs : List (Report κ ν σ)) :
    sourceChecks inv rs =
      (inv.entries.flatMap fun e =>
          resolve (pooled rs) e.key ::
            e.mandatory.map fun s => resolve (pooled (fromSource s rs)) e.key) ++
        if inv.certified = true ∧ inv.entries ≠ [] then [] else [.unknown] := by
  unfold sourceChecks checksFor
  congr 1
  · simp only [SourceInventory.encode, List.map_flatMap, List.map_cons, List.map_map]
    congr 1
    funext e
    rw [resolve_aggregate]
    congr 1
    apply List.map_congr_left
    intro s _
    exact resolve_source rs e.key s
  · have ce : (inv.encode.certified && !inv.encode.keys.isEmpty) =
        decide (inv.certified = true ∧ inv.entries ≠ []) := by
      rcases h : inv.entries with _ | ⟨e, es⟩ <;> cases c : inv.certified <;>
        simp [SourceInventory.encode, h, c]
    rw [ce]
    by_cases c : inv.certified = true ∧ inv.entries ≠ [] <;> simp [c]

/-! ## Endorsement -/

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] in
theorem reported_met {js : List (Obligation κ ν × Result)} {o : Obligation κ ν} :
    Reported js o .met ↔ (∃ r, (o, r) ∈ js) ∧ ∀ r, (o, r) ∈ js → r = .met := by
  unfold Reported
  constructor
  · rintro (⟨_, h⟩ | h | ⟨_, h⟩)
    · cases h
    · exact h
    · cases h
  · intro h
    exact .inr (.inl h)

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] in
theorem mem_encode {inv : SourceInventory κ ν σ} {k : Obligation κ (ν × Role σ)} :
    k ∈ inv.encode.keys ↔ (∃ e ∈ inv.entries, k = e.key.tagged .aggregate) ∨
      ∃ e ∈ inv.entries, ∃ s ∈ e.mandatory, k = e.key.tagged (.source s) := by
  simp only [SourceInventory.encode, List.mem_flatMap, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨e, me, rfl | ⟨s, ms, rfl⟩⟩
    · exact .inl ⟨e, me, rfl⟩
    · exact .inr ⟨e, me, s, ms, rfl⟩
  · rintro (⟨e, me, rfl⟩ | ⟨e, me, s, ms, rfl⟩)
    · exact ⟨e, me, .inl rfl⟩
    · exact ⟨e, me, .inr ⟨s, ms, rfl⟩⟩

/-- A request's checks are endorsed exactly when its inventory is certified and nonempty and every
obligation has a met aggregate and a met finding of each designated mandatory source. -/
theorem endorsed_iff (inv : SourceInventory κ ν σ) (rs : List (Report κ ν σ)) :
    Endorsed (sourceChecks inv rs) ↔ SourcesMet inv rs := by
  unfold sourceChecks
  rw [checks_endorsed_iff]
  constructor
  · rintro ⟨c, ne, all⟩
    refine ⟨c, fun e => ne ((encode_empty inv).mpr e), fun e me => ⟨?_, fun s ms => ?_⟩⟩
    · exact (reported_congr (fun _ => obs_aggregate) _).mp
        (reported_met.mpr (all _ (mem_encode.mpr (.inl ⟨e, me, rfl⟩))))
    · exact (reported_congr (fun _ => obs_source) _).mp
        (reported_met.mpr (all _ (mem_encode.mpr (.inr ⟨e, me, s, ms, rfl⟩))))
  · rintro ⟨c, ne, all⟩
    refine ⟨c, fun e => ne ((encode_empty inv).mp e), fun k mk => ?_⟩
    rcases mem_encode.mp mk with ⟨e, me, rfl⟩ | ⟨e, me, s, ms, rfl⟩
    · exact reported_met.mp ((reported_congr (fun _ => obs_aggregate) _).mpr (all e me).1)
    · exact reported_met.mp ((reported_congr (fun _ => obs_source) _).mpr ((all e me).2 s ms))

/-! ## Findings -/

section Findings
omit [DecidableEq κ] [DecidableEq ν]

section Pooled
omit [DecidableEq σ]

theorem pooled_met {us : List (Report κ ν σ)} {o : Obligation κ ν} :
    Reported (pooled us) o .met ↔
      (∃ r ∈ us, r.key = o) ∧ ∀ r ∈ us, r.key = o → r.result = .met := by
  rw [reported_met]
  constructor
  · rintro ⟨⟨v, m⟩, all⟩
    obtain ⟨r, mr, ko, -⟩ := mem_pooled.mp m
    exact ⟨⟨r, mr, ko⟩, fun r' m' k' => all _ (mem_pooled.mpr ⟨r', m', k', rfl⟩)⟩
  · rintro ⟨⟨r, mr, ko⟩, all⟩
    refine ⟨⟨r.result, mem_pooled.mpr ⟨r, mr, ko, rfl⟩⟩, fun v m => ?_⟩
    obtain ⟨r', m', k', rfl⟩ := mem_pooled.mp m
    exact all r' m' k'

theorem pooled_agree {us : List (Report κ ν σ)} {o : Obligation κ ν} {v : Result}
    (ex : ∃ r ∈ us, r.key = o) (all : ∀ r ∈ us, r.key = o → r.result = v) :
    Reported (pooled us) o v := by
  obtain ⟨r, mr, ko⟩ := ex
  refine .inr (.inl ⟨⟨r.result, mem_pooled.mpr ⟨r, mr, ko, rfl⟩⟩, fun w m => ?_⟩)
  obtain ⟨r', m', k', rfl⟩ := mem_pooled.mp m
  exact all r' m' k'

theorem pooled_silent {us : List (Report κ ν σ)} {o : Obligation κ ν}
    (none : ∀ r ∈ us, r.key ≠ o) : Reported (pooled us) o .unknown :=
  .inl ⟨fun v m => by
    obtain ⟨r, mr, ko, -⟩ := mem_pooled.mp m
    exact none r mr ko, rfl⟩

theorem pooled_inconsistent {us : List (Report κ ν σ)} {o : Obligation κ ν} :
    Reported (pooled us) o .inconsistent ↔
      (∃ r₁ ∈ us, ∃ r₂ ∈ us, r₁.key = o ∧ r₂.key = o ∧ r₁.result ≠ r₂.result) ∨
        ((∃ r ∈ us, r.key = o) ∧ ∀ r ∈ us, r.key = o → r.result = .inconsistent) := by
  unfold Reported
  constructor
  · rintro (⟨_, h⟩ | ⟨⟨v, m⟩, all⟩ | ⟨⟨v₁, v₂, m₁, m₂, ne⟩, -⟩)
    · cases h
    · obtain ⟨r, mr, ko, -⟩ := mem_pooled.mp m
      exact .inr ⟨⟨r, mr, ko⟩, fun r' m' k' => all _ (mem_pooled.mpr ⟨r', m', k', rfl⟩)⟩
    · obtain ⟨r₁, m₁', k₁, rfl⟩ := mem_pooled.mp m₁
      obtain ⟨r₂, m₂', k₂, rfl⟩ := mem_pooled.mp m₂
      exact .inl ⟨r₁, m₁', r₂, m₂', k₁, k₂, ne⟩
  · rintro (⟨r₁, m₁, r₂, m₂, k₁, k₂, ne⟩ | ⟨ex, all⟩)
    · exact .inr (.inr ⟨⟨r₁.result, r₂.result, mem_pooled.mpr ⟨r₁, m₁, k₁, rfl⟩,
        mem_pooled.mpr ⟨r₂, m₂, k₂, rfl⟩, ne⟩, rfl⟩)
    · exact pooled_agree ex all

theorem aggregate_met_iff {rs : List (Report κ ν σ)} {o : Obligation κ ν} :
    Aggregate rs o .met ↔ (∃ r ∈ rs, r.key = o) ∧ ∀ r ∈ rs, r.key = o → r.result = .met :=
  pooled_met

/-- With no report of the key, of any source, the aggregate is unknown. -/
theorem aggregate_silent {rs : List (Report κ ν σ)} {o : Obligation κ ν}
    (none : ∀ r ∈ rs, r.key ≠ o) : Aggregate rs o .unknown :=
  pooled_silent none

/-- Explicit unknown reports, and no other report of the key, give unknown. -/
theorem aggregate_explicit_unknown {rs : List (Report κ ν σ)} {o : Obligation κ ν}
    (ex : ∃ r ∈ rs, r.key = o) (all : ∀ r ∈ rs, r.key = o → r.result = .unknown) :
    Aggregate rs o .unknown :=
  pooled_agree ex all

theorem aggregate_inconsistent_iff {rs : List (Report κ ν σ)} {o : Obligation κ ν} :
    Aggregate rs o .inconsistent ↔
      (∃ r₁ ∈ rs, ∃ r₂ ∈ rs, r₁.key = o ∧ r₂.key = o ∧ r₁.result ≠ r₂.result) ∨
        ((∃ r ∈ rs, r.key = o) ∧ ∀ r ∈ rs, r.key = o → r.result = .inconsistent) :=
  pooled_inconsistent

theorem pooled_unknown {us : List (Report κ ν σ)} {o : Obligation κ ν} :
    Reported (pooled us) o .unknown ↔ (∀ r ∈ us, r.key ≠ o) ∨
      ((∃ r ∈ us, r.key = o) ∧ ∀ r ∈ us, r.key = o → r.result = .unknown) := by
  constructor
  · rintro (⟨none, -⟩ | ⟨⟨v, m⟩, all⟩ | ⟨-, h⟩)
    · exact .inl fun r m k => none r.result (mem_pooled.mpr ⟨r, m, k, rfl⟩)
    · obtain ⟨r, mr, ko, -⟩ := mem_pooled.mp m
      exact .inr ⟨⟨r, mr, ko⟩, fun r' m' k' => all _ (mem_pooled.mpr ⟨r', m', k', rfl⟩)⟩
    · cases h
  · rintro (none | ⟨ex, all⟩)
    · exact pooled_silent none
    · exact pooled_agree ex all

/-- The aggregate is unknown exactly when no report has the key or every report of the key is an
explicit unknown. -/
theorem aggregate_unknown_iff {rs : List (Report κ ν σ)} {o : Obligation κ ν} :
    Aggregate rs o .unknown ↔ (∀ r ∈ rs, r.key ≠ o) ∨
      ((∃ r ∈ rs, r.key = o) ∧ ∀ r ∈ rs, r.key = o → r.result = .unknown) :=
  pooled_unknown

/-- Agreeing reports of the key give their common value. -/
theorem aggregate_of_agree {rs : List (Report κ ν σ)} {o : Obligation κ ν} {v : Result}
    (ex : ∃ r ∈ rs, r.key = o) (all : ∀ r ∈ rs, r.key = o → r.result = v) : Aggregate rs o v :=
  pooled_agree ex all

end Pooled

theorem single_met_iff {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ} :
    Single rs o s .met ↔ (∃ r ∈ rs, r.source = s ∧ r.key = o) ∧
      ∀ r ∈ rs, r.source = s → r.key = o → r.result = .met := by
  unfold Single
  rw [pooled_met]
  simp only [mem_fromSource, and_imp]
  constructor
  · rintro ⟨⟨r, ⟨m, rs'⟩, ko⟩, all⟩
    exact ⟨⟨r, m, rs', ko⟩, fun r' m' s' k' => all r' m' s' k'⟩
  · rintro ⟨⟨r, m, rs', ko⟩, all⟩
    exact ⟨⟨r, ⟨m, rs'⟩, ko⟩, fun r' m' s' k' => all r' m' s' k'⟩

/-- A source with no report of the key has the finding unknown: silence is the absence of
reports. -/
theorem single_silent {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ}
    (none : ∀ r ∈ rs, r.source = s → r.key ≠ o) : Single rs o s .unknown :=
  pooled_silent fun r m => none r (mem_fromSource.mp m).1 (mem_fromSource.mp m).2

theorem single_explicit_unknown {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ}
    (ex : ∃ r ∈ rs, r.source = s ∧ r.key = o)
    (all : ∀ r ∈ rs, r.source = s → r.key = o → r.result = .unknown) :
    Single rs o s .unknown := by
  obtain ⟨r, m, rs', ko⟩ := ex
  exact pooled_agree ⟨r, mem_fromSource.mpr ⟨m, rs'⟩, ko⟩
    fun r' m' k' => all r' (mem_fromSource.mp m').1 (mem_fromSource.mp m').2 k'

theorem single_inconsistent_iff {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ} :
    Single rs o s .inconsistent ↔
      (∃ r₁ ∈ rs, ∃ r₂ ∈ rs, r₁.source = s ∧ r₂.source = s ∧ r₁.key = o ∧ r₂.key = o ∧
        r₁.result ≠ r₂.result) ∨
        ((∃ r ∈ rs, r.source = s ∧ r.key = o) ∧
          ∀ r ∈ rs, r.source = s → r.key = o → r.result = .inconsistent) := by
  unfold Single
  rw [pooled_inconsistent]
  simp only [mem_fromSource, and_imp]
  constructor
  · rintro (⟨r₁, ⟨m₁, s₁⟩, r₂, ⟨m₂, s₂⟩, k₁, k₂, ne⟩ | ⟨⟨r, ⟨m, s'⟩, ko⟩, all⟩)
    · exact .inl ⟨r₁, m₁, r₂, m₂, s₁, s₂, k₁, k₂, ne⟩
    · exact .inr ⟨⟨r, m, s', ko⟩, fun r' m' s'' k' => all r' m' s'' k'⟩
  · rintro (⟨r₁, m₁, r₂, m₂, s₁, s₂, k₁, k₂, ne⟩ | ⟨⟨r, m, s', ko⟩, all⟩)
    · exact .inl ⟨r₁, ⟨m₁, s₁⟩, r₂, ⟨m₂, s₂⟩, k₁, k₂, ne⟩
    · exact .inr ⟨⟨r, ⟨m, s'⟩, ko⟩, fun r' m' s'' k' => all r' m' s'' k'⟩

/-- A source's finding is unknown exactly when it has no report of the key or every one of its
reports of the key is an explicit unknown. -/
theorem single_unknown_iff {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ} :
    Single rs o s .unknown ↔ (∀ r ∈ rs, r.source = s → r.key ≠ o) ∨
      ((∃ r ∈ rs, r.source = s ∧ r.key = o) ∧
        ∀ r ∈ rs, r.source = s → r.key = o → r.result = .unknown) := by
  unfold Single
  rw [pooled_unknown]
  simp only [mem_fromSource, and_imp]
  constructor
  · rintro (none | ⟨⟨r, ⟨m, s'⟩, ko⟩, all⟩)
    · exact .inl fun r m s' => none r m s'
    · exact .inr ⟨⟨r, m, s', ko⟩, fun r' m' s'' k' => all r' m' s'' k'⟩
  · rintro (none | ⟨⟨r, m, s', ko⟩, all⟩)
    · exact .inl fun r m s' => none r m s'
    · exact .inr ⟨⟨r, ⟨m, s'⟩, ko⟩, fun r' m' s'' k' => all r' m' s'' k'⟩

theorem single_of_agree {rs : List (Report κ ν σ)} {o : Obligation κ ν} {s : σ} {v : Result}
    (ex : ∃ r ∈ rs, r.source = s ∧ r.key = o)
    (all : ∀ r ∈ rs, r.source = s → r.key = o → r.result = v) : Single rs o s v := by
  obtain ⟨r, m, rs', ko⟩ := ex
  exact pooled_agree ⟨r, mem_fromSource.mpr ⟨m, rs'⟩, ko⟩
    fun r' m' k' => all r' (mem_fromSource.mp m').1 (mem_fromSource.mp m').2 k'

/-- A missing mandatory report is not a disagreement: reports of the key that agree on met give a
met aggregate, while each source without a report of the key has the finding unknown. -/
theorem missing_not_conflict {rs : List (Report κ ν σ)} {o : Obligation κ ν}
    (ex : ∃ r ∈ rs, r.key = o) (all : ∀ r ∈ rs, r.key = o → r.result = .met) :
    Aggregate rs o .met ∧ ∀ s, (∀ r ∈ rs, r.source = s → r.key ≠ o) → Single rs o s .unknown :=
  ⟨aggregate_of_agree ex all, fun _ none => single_silent none⟩

end Findings

/-! ## Invariance and substitution -/

/-- The checks depend only on which reports are present: their order and repetition do not
count. -/
theorem checks_congr (inv : SourceInventory κ ν σ) {rs rs' : List (Report κ ν σ)}
    (same : ∀ r, r ∈ rs ↔ r ∈ rs') : sourceChecks inv rs = sourceChecks inv rs' := by
  rw [checks_values, checks_values]
  have agg : ∀ o, resolve (pooled rs) o = resolve (pooled rs') o := fun o =>
    resolve_congr fun v => by simp only [mem_pooled, same]
  have src : ∀ o s, resolve (pooled (fromSource s rs)) o = resolve (pooled (fromSource s rs')) o :=
    fun o s => resolve_congr fun v => by simp only [mem_pooled, mem_fromSource, same]
  simp only [agg, src]

/-- A repeated report changes no check. -/
theorem checks_duplicate (inv : SourceInventory κ ν σ) {rs : List (Report κ ν σ)}
    {r : Report κ ν σ} (m : r ∈ rs) : sourceChecks inv (rs ++ [r]) = sourceChecks inv rs :=
  checks_congr inv fun x => by
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun e => e ▸ m), .inl⟩

omit [DecidableEq κ] [DecidableEq ν] in
/-- A report of another source never enters a source's finding. -/
theorem single_other {rs : List (Report κ ν σ)} {r : Report κ ν σ} {s : σ} (ne : r.source ≠ s)
    (o : Obligation κ ν) (v : Result) : Single (rs ++ [r]) o s v ↔ Single rs o s v := by
  unfold Single fromSource
  rw [List.filter_append]
  simp [ne]

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] in
/-- A report of another key enters no aggregate of the obligation. -/
theorem aggregate_other_key {rs : List (Report κ ν σ)} {r : Report κ ν σ} {o : Obligation κ ν}
    (ne : r.key ≠ o) (v : Result) : Aggregate (rs ++ [r]) o v ↔ Aggregate rs o v := by
  unfold Aggregate
  apply reported_congr
  intro w
  simp only [mem_pooled, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨x, m | m, k, h⟩
    · exact ⟨x, m, k, h⟩
    · subst m
      exact absurd k ne
  · rintro ⟨x, m, k, h⟩
    exact ⟨x, .inl m, k, h⟩

omit [DecidableEq κ] [DecidableEq ν] in
/-- A report of another key enters no source's finding of the obligation. -/
theorem single_other_key {rs : List (Report κ ν σ)} {r : Report κ ν σ} {o : Obligation κ ν}
    (ne : r.key ≠ o) (s : σ) (v : Result) : Single (rs ++ [r]) o s v ↔ Single rs o s v := by
  unfold Single fromSource
  rw [List.filter_append]
  by_cases h : r.source = s
  · have := aggregate_other_key (rs := rs.filter fun x => decide (x.source = s)) ne v
    simpa [h, Aggregate] using this
  · simp [h]

/-- A report whose key is no obligation of the inventory, such as a report of another visit,
operation, rule, or period, changes no check. -/
theorem checks_other_key (inv : SourceInventory κ ν σ) (rs : List (Report κ ν σ))
    {r : Report κ ν σ} (other : ∀ e ∈ inv.entries, r.key ≠ e.key) :
    sourceChecks inv (rs ++ [r]) = sourceChecks inv rs := by
  rw [checks_values, checks_values]
  congr 1
  apply List.flatMap_congr
  intro e me
  have agg : resolve (pooled (rs ++ [r])) e.key = resolve (pooled rs) e.key :=
    (aggregate_iff _ _ _).mpr
      ((aggregate_other_key (other e me) _).mpr ((aggregate_iff _ _ _).mp rfl))
  have src : ∀ s, resolve (pooled (fromSource s (rs ++ [r]))) e.key =
      resolve (pooled (fromSource s rs)) e.key := fun s =>
    (single_iff _ _ _ _).mpr ((single_other_key (other e me) s _).mpr ((single_iff _ _ _ _).mp rfl))
  simp only [agg, src]

/-- A designated mandatory source without a report of the obligation's exact key withholds the
request, whatever the other sources report and whatever that source reports for other keys. -/
theorem missing_withholds (inv : SourceInventory κ ν σ) (rs : List (Report κ ν σ))
    {e : Entry κ ν σ} (me : e ∈ inv.entries) {s : σ} (ms : s ∈ e.mandatory)
    (none : ∀ r ∈ rs, r.source = s → r.key ≠ e.key) : ¬ Endorsed (sourceChecks inv rs) := by
  rw [endorsed_iff]
  intro h
  have u := single_silent (o := e.key) none
  exact absurd (reported_unique u ((h.2.2 e me).2 s ms)) (by decide)

/-- A report of a source that is mandatory for no obligation of the inventory enters only the
aggregates: each mandatory source's value is that of its own reports. -/
theorem optional_only_aggregate (inv : SourceInventory κ ν σ) (rs : List (Report κ ν σ))
    {r : Report κ ν σ} (optional : ∀ e ∈ inv.entries, r.source ∉ e.mandatory) :
    sourceChecks inv (rs ++ [r]) =
      (inv.entries.flatMap fun e =>
          resolve (pooled (rs ++ [r])) e.key ::
            e.mandatory.map fun s => resolve (pooled (fromSource s rs)) e.key) ++
        if inv.certified = true ∧ inv.entries ≠ [] then [] else [.unknown] := by
  rw [checks_values]
  congr 1
  apply List.flatMap_congr
  intro e me
  congr 1
  apply List.map_congr_left
  intro s ms
  have ne : r.source ≠ s := fun h => optional e me (by rw [h]; exact ms)
  exact (single_iff (rs ++ [r]) e.key s _).mpr
    ((single_other (rs := rs) ne e.key _).mpr ((single_iff rs e.key s _).mp rfl))

omit [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] in
/-- A silent source gives no observation of its own key for any obligation. -/
theorem silent_observations {rs : List (Report κ ν σ)} {s : σ} (silent : ∀ r ∈ rs, r.source ≠ s)
    (o : Obligation κ ν) (v : Result) : (o.tagged (.source s), v) ∉ observations rs := by
  intro m
  obtain ⟨r, mr, e | e, -⟩ := mem_observations.mp m
  · cases (tagged_inj.mp e).2
  · obtain ⟨-, h⟩ := tagged_inj.mp e
    cases h
    exact silent r mr rfl

/-! ## The host over the compiled ledger calls -/

section Host
omit [DecidableEq κ]

theorem run_snoc (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) (x : Console ν σ) :
    Sources.run bind (steps ++ [x]) = Sources.step bind (Sources.run bind steps) x := by
  simp [Sources.run, List.foldl_append]

/-- After any console steps, the reports among the events are exactly the reports of the
console steps, in order. -/
theorem reports_run (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) :
    reportsOf (Sources.run bind steps).seen = steps.filterMap Console.report? := by
  induction steps using concat_induction with
  | nil => rfl
  | concat steps x ih =>
    rw [run_snoc, List.filterMap_append, ← ih]
    cases x <;> simp [Sources.step, reportsOf, List.filterMap_append, Console.report?,
      Console.request]

/-- After any console steps, the records among the events are the ledger's records of the
host's history, with the decisions that the specification gives, and the tables are the word run
over that history. -/
theorem host_invariant (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) :
    (Sources.run bind steps).seen.filterMap Composite.Seen.record? =
        labels bind ((Sources.run bind steps).history bind) ∧
      (Sources.run bind steps).tables =
        Storage.run bind ((Sources.run bind steps).history bind) := by
  induction steps using concat_induction with
  | nil => exact ⟨rfl, rfl⟩
  | concat steps x ih =>
    rw [run_snoc]
    generalize Sources.run bind steps = C at ih ⊢
    obtain ⟨recs, tabs⟩ := ih
    cases x with
    | report r =>
      refine ⟨?_, tabs⟩
      simp [Sources.step, List.filterMap_append, Composite.Seen.record?, recs,
        Composite.HostState.history]
    | observe k o => exact record_step bind (.observe k o) recs tabs rfl
    | notice r n => exact record_step bind (.notice r n) recs tabs rfl
    | propose k ext complete inv => exact record_step bind _ recs tabs rfl
    | reconcile k inv => exact record_step bind _ recs tabs rfl

/-- The input of a proposal after the host state `C`, with the source checks of its inventory. -/
abbrev proposeInput (bind : UInt64 → Visit Pair) (C : HostState (Report UInt64 ν σ)) (k : UInt64)
    (ext : List UInt64) (complete : Bool) (inv : SourceInventory UInt64 ν σ) : Input Pair UInt64 :=
  (Request.propose k ext complete (sourceChecks inv (reportsOf C.seen))).input bind
    (recorded bind) (C.history bind)

abbrev reconcileInput (bind : UInt64 → Visit Pair) (C : HostState (Report UInt64 ν σ))
    (k : UInt64) (inv : SourceInventory UInt64 ν σ) : Input Pair UInt64 :=
  (Request.reconcile k (sourceChecks inv (reportsOf C.seen))).input bind (recorded bind)
    (C.history bind)

/-- The calls of a proposal's input on the tables of any run reply grant exactly when the source
checks are met and the ledger's conditions hold. -/
theorem grant_iff (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) (k : UInt64)
    (ext : List UInt64) (complete : Bool) (inv : SourceInventory UInt64 ν σ) :
    ((Sources.run bind steps).tables.call bind
        (proposeInput bind (Sources.run bind steps) k ext complete inv)).2 = 2 ↔
      SourcesMet inv (reportsOf (Sources.run bind steps).seen) ∧
        ¬ Used (labels bind ((Sources.run bind steps).history bind)) k ∧ complete = true ∧
        ¬ Active bind (labels bind ((Sources.run bind steps).history bind)) (bind k).runway ∧
        ∀ j, (bind j).runway = (bind k).runway →
          ¬ Open (labels bind ((Sources.run bind steps).history bind)) j := by
  obtain ⟨-, tabs⟩ := host_invariant bind steps
  generalize Sources.run bind steps = C at tabs ⊢
  rw [tabs, (call_step (storage_run bind _) _).1, step_reply (run_represents bind _),
    ← endorsed_iff]
  have g := build_grant_iff bind (enumerations_complete bind).1 (C.history bind) k ext complete
    (sourceChecks inv (reportsOf C.seen))
  constructor
  · intro h
    obtain ⟨u, c, e, a, o⟩ := g.mp (code_inj (b := Reply.granted) h)
    exact ⟨e, u, c, a, o⟩
  · rintro ⟨e, u, c, a, o⟩
    rw [g.mpr ⟨u, c, e, a, o⟩]
    rfl

/-- The calls of a reconciliation's input on the tables of any run reply reconciled exactly when
the source checks are met and the visit holds a grant or has an open duty. -/
theorem release_iff (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) (k : UInt64)
    (inv : SourceInventory UInt64 ν σ) :
    ((Sources.run bind steps).tables.call bind
        (reconcileInput bind (Sources.run bind steps) k inv)).2 = 3 ↔
      SourcesMet inv (reportsOf (Sources.run bind steps).seen) ∧
        Outstanding (labels bind ((Sources.run bind steps).history bind)) k := by
  obtain ⟨-, tabs⟩ := host_invariant bind steps
  generalize Sources.run bind steps = C at tabs ⊢
  rw [tabs, (call_step (storage_run bind _) _).1, step_reply (run_represents bind _)]
  constructor
  · intro g
    obtain ⟨o, e⟩ := (specReply_reconcile bind _ k _).mp (code_inj (b := Reply.reconciled) g)
    exact ⟨(endorsed_iff _ _).mp e, o⟩
  · rintro ⟨e, o⟩
    have : specReply bind (labels bind (C.history bind)) (reconcileInput bind C k inv) =
        .reconciled :=
      (specReply_reconcile bind _ k _).mpr ⟨o, (endorsed_iff _ _).mpr e⟩
    rw [this]
    rfl

/-- Every run of the source host, of any length and interleaving: (a) the actual WebAssembly calls
of the host's history follow `Steps` from empty tables, as `LedgerExport.hostSeries` states;
(b) the reports among the events are the console's reports in order, and the records among
them and the tables are those of that history; (c) the calls of
the next proposal's input reply grant exactly when `SourcesMet` holds for its inventory under the
reports so far, the visit is fresh, the roster is stated complete, no visit holds the runway, and
no visit of the runway has an open duty; and (d) the calls of the next reconciliation's input
reply reconciled exactly when `SourcesMet` holds for its inventory and the visit holds a grant or
has an open duty. -/
def SourcesSeries (ν σ : Type) [DecidableEq ν] [DecidableEq σ] (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (bind : UInt64 → Visit Pair)
    (steps : List (Console ν σ)),
    Steps mod env store bind Storage.empty [] ((Sources.run bind steps).history bind) ∧
    reportsOf (Sources.run bind steps).seen = steps.filterMap Console.report? ∧
    (Sources.run bind steps).seen.filterMap Composite.Seen.record? =
      labels bind ((Sources.run bind steps).history bind) ∧
    (Sources.run bind steps).tables = Storage.run bind ((Sources.run bind steps).history bind) ∧
    (∀ k ext complete inv,
      ((Sources.run bind steps).tables.call bind
          (proposeInput bind (Sources.run bind steps) k ext complete inv)).2 = 2 ↔
        SourcesMet inv (reportsOf (Sources.run bind steps).seen) ∧
        ¬ Used (labels bind ((Sources.run bind steps).history bind)) k ∧ complete = true ∧
        ¬ Active bind (labels bind ((Sources.run bind steps).history bind)) (bind k).runway ∧
        ∀ j, (bind j).runway = (bind k).runway →
          ¬ Open (labels bind ((Sources.run bind steps).history bind)) j) ∧
    (∀ k inv,
      ((Sources.run bind steps).tables.call bind
          (reconcileInput bind (Sources.run bind steps) k inv)).2 = 3 ↔
        SourcesMet inv (reportsOf (Sources.run bind steps).seen) ∧
        Outstanding (labels bind ((Sources.run bind steps).history bind)) k)

theorem sourcesSeries (ν σ : Type) [DecidableEq ν] [DecidableEq σ] :
    SourcesSeries ν σ compiled.module := by
  intro env store bind steps
  obtain ⟨recs, tabs⟩ := host_invariant bind steps
  have hs := hostSeries env store bind (recorded bind) (enumerations_complete bind).1
    (Sources.run bind steps).requests
  exact ⟨hs.1, reports_run bind steps, recs, tabs, grant_iff bind steps, release_iff bind steps⟩

theorem accepted_propose (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64)) (k : UInt64)
    (roster : List UInt64) (complete : Bool) (cs : List Result) :
    accepted ((Storage.run bind h).call bind (.propose k roster complete cs)).2 = true ↔
      ((Storage.run bind h).call bind (.propose k roster complete cs)).2 = 2 := by
  rw [(call_step (storage_run bind _) _).1, step_reply (run_represents bind _), accepted_iff]
  obtain ⟨a, b⟩ := propose_reply bind (labels bind h) k roster complete cs
  constructor
  · rintro (e | e | e)
    · exact absurd e a
    · rw [e]
      rfl
    · exact absurd e b
  · intro g
    exact .inr (.inl (code_inj (b := Reply.granted) g))

theorem accepted_reconcile (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64)) (k : UInt64)
    (cs : List Result) :
    accepted ((Storage.run bind h).call bind (.reconcile k cs)).2 = true ↔
      ((Storage.run bind h).call bind (.reconcile k cs)).2 = 3 := by
  rw [(call_step (storage_run bind _) _).1, step_reply (run_represents bind _), accepted_iff]
  obtain ⟨a, b⟩ := reconcile_reply bind (labels bind h) k cs
  constructor
  · rintro (e | e | e)
    · exact absurd e a
    · exact absurd e b
    · rw [e]
      rfl
  · intro g
    exact .inr (.inr (code_inj (b := Reply.reconciled) g))

/-- The host's step on a proposal records its input with a decision that is accepted exactly when
the source checks of its inventory are met under the reports so far and the ledger's conditions
hold. -/
theorem propose_decision (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) (k : UInt64)
    (ext : List UInt64) (complete : Bool) (inv : SourceInventory UInt64 ν σ) :
    ∃ b, (Sources.run bind (steps ++ [.propose k ext complete inv])).seen =
        (Sources.run bind steps).seen ++
          [.record ⟨proposeInput bind (Sources.run bind steps) k ext complete inv, b⟩] ∧
      (b = true ↔ SourcesMet inv (reportsOf (Sources.run bind steps).seen) ∧
        ¬ Used (labels bind ((Sources.run bind steps).history bind)) k ∧ complete = true ∧
        ¬ Active bind (labels bind ((Sources.run bind steps).history bind)) (bind k).runway ∧
        ∀ j, (bind j).runway = (bind k).runway →
          ¬ Open (labels bind ((Sources.run bind steps).history bind)) j) := by
  rw [run_snoc]
  refine ⟨_, rfl, ?_⟩
  rw [← grant_iff bind steps]
  obtain ⟨-, tabs⟩ := host_invariant bind steps
  generalize Sources.run bind steps = C at tabs ⊢
  rw [tabs]
  exact accepted_propose bind _ _ _ _ _

/-- The host's step on a reconciliation records its input with a decision that is accepted exactly
when the source checks of its inventory are met under the reports so far and the visit holds a
grant or has an open duty. -/
theorem reconcile_decision (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) (k : UInt64)
    (inv : SourceInventory UInt64 ν σ) :
    ∃ b, (Sources.run bind (steps ++ [.reconcile k inv])).seen =
        (Sources.run bind steps).seen ++
          [.record ⟨reconcileInput bind (Sources.run bind steps) k inv, b⟩] ∧
      (b = true ↔ SourcesMet inv (reportsOf (Sources.run bind steps).seen) ∧
        Outstanding (labels bind ((Sources.run bind steps).history bind)) k) := by
  rw [run_snoc]
  refine ⟨_, rfl, ?_⟩
  rw [← release_iff bind steps]
  obtain ⟨-, tabs⟩ := host_invariant bind steps
  generalize Sources.run bind steps = C at tabs ⊢
  rw [tabs]
  exact accepted_reconcile bind _ _ _

/-- Over every run of the source host, at most one visit holds each runway, and a duty that
coexists with a grant on its runway was closed at the grant and opened after it. -/
theorem sources_exclusion (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) :
    (∀ j k, Holds (labels bind ((Sources.run bind steps).history bind)) j →
      Holds (labels bind ((Sources.run bind steps).history bind)) k →
      (bind j).runway = (bind k).runway → j = k) ∧
    ∀ j k, Holds (labels bind ((Sources.run bind steps).history bind)) k →
      Open (labels bind ((Sources.run bind steps).history bind)) j →
      (bind j).runway = (bind k).runway →
      ∃ u y w, labels bind ((Sources.run bind steps).history bind) = u ++ y :: w ∧
        Granted k y ∧ ¬ Open u j ∧ (∀ z ∈ w, ¬ Released k z) ∧ ∃ z ∈ w, Opening j z :=
  ⟨fun _ _ hj hk same => exclusive bind _ hj hk same,
    fun _ _ hk oj same => build_duty_after_grant bind (enumerations_complete bind).1 _ hk oj same⟩

end Host

end Demos.ATC.Sources
