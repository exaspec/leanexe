module

public import Demos.ATC.Composite

@[expose] public section

/-! The composite host against the specification.

* The value of a key is exactly `Reported` (`resolve_iff`), and a request's checks are endorsed
  exactly when `AllMet` holds (`checks_endorsed_iff`).  The checks read only the judgments of the
  inventory's keys (`checks_exact`).
* A monitor with a meaning reports its `spec` of the projected actual events (`eval_meaning`), so
  the family's judgments are the meanings' judgments (`judgments_spec`), unchanged by actual
  events outside every projection, wherever they come (`judgments_unrelated`), and determined by
  the projected prefixes (`judgments_congr`).  A request's checks are unchanged by actual events
  outside the projections of the monitors that answer its keys (`checks_unrelated`).
* After any console steps, the actual events' records are the ledger's records of the built
  history and the tables are the word run over it (`host_invariant`).  `compositeSeries` connects
  every run to the actual WebAssembly calls through `Steps`, by `LedgerExport.hostSeries`, with the
  exact grant and release criteria.  `release_isolation` and `host_exclusion` state the release's
  isolation and the exclusion of conflicting grants over every interleaving. -/

namespace Demos.ATC.Composite

open Demos.ATC.Ledger Demos.ATC.Ledger.Words Wasm LeanExe.Pipeline

variable {α ε σ ρ κ ν : Type}

/-! ## The value of a key and the checks -/

section Values
variable [DecidableEq κ] [DecidableEq ν]

theorem mem_values {js : List (Obligation κ ν × Result)} {o : Obligation κ ν} {r : Result} :
    r ∈ js.filterMap (fun j => if j.1 = o then some j.2 else none) ↔ (o, r) ∈ js := by
  constructor
  · intro m
    obtain ⟨⟨o', r'⟩, mem, h⟩ := List.mem_filterMap.mp m
    simp only at h
    split at h
    · rename_i e
      cases h
      rw [← e]
      exact mem
    · cases h
  · intro m
    exact List.mem_filterMap.mpr ⟨(o, r), m, by simp⟩

theorem resolve_reported (js : List (Obligation κ ν × Result)) (o : Obligation κ ν) :
    Reported js o (resolve js o) := by
  unfold resolve
  have mem : ∀ r, r ∈ js.filterMap (fun j => if j.1 = o then some j.2 else none) ↔ (o, r) ∈ js :=
    fun _ => mem_values
  generalize js.filterMap (fun j => if j.1 = o then some j.2 else none) = vs at mem ⊢
  cases vs with
  | nil => exact .inl ⟨fun r h => by simpa using (mem r).mpr h, rfl⟩
  | cons r rs =>
    by_cases all : rs.all (· == r) = true
    · simp only [all, ↓reduceIte]
      refine .inr (.inl ⟨⟨r, (mem r).mp (by simp)⟩, fun r' h => ?_⟩)
      rcases List.mem_cons.mp ((mem r').mpr h) with rfl | m
      · rfl
      · simpa using List.all_eq_true.mp all r' m
    · simp only [all, Bool.false_eq_true, ↓reduceIte]
      refine .inr (.inr ⟨?_, rfl⟩)
      simp only [List.all_eq_true, beq_iff_eq, not_forall] at all
      obtain ⟨x, m, ne⟩ := all
      exact ⟨r, x, (mem r).mp (by simp), (mem x).mp (by simp [m]), fun e => ne e.symm⟩

omit [DecidableEq κ] [DecidableEq ν] in
theorem reported_unique {js : List (Obligation κ ν × Result)} {o : Obligation κ ν}
    {v w : Result} (hv : Reported js o v) (hw : Reported js o w) : v = w := by
  rcases hv with ⟨none, rfl⟩ | ⟨⟨r, m⟩, all⟩ | ⟨⟨r₁, r₂, m₁, m₂, ne⟩, rfl⟩ <;>
    rcases hw with ⟨none', rfl⟩ | ⟨⟨r', m'⟩, all'⟩ | ⟨⟨r₁', r₂', m₁', m₂', ne'⟩, rfl⟩
  · rfl
  · exact absurd m' (none r')
  · exact absurd m₁' (none r₁')
  · exact absurd m (none' r)
  · exact (all r m).symm.trans (all' r m)
  · exact absurd ((all r₁' m₁').trans (all r₂' m₂').symm) ne'
  · exact absurd m₁ (none' r₁)
  · exact absurd ((all' r₁ m₁).trans (all' r₂ m₂).symm) ne
  · rfl

/-- `resolve` gives exactly the value that `Reported` describes. -/
theorem resolve_iff (js : List (Obligation κ ν × Result)) (o : Obligation κ ν) (v : Result) :
    resolve js o = v ↔ Reported js o v :=
  ⟨fun e => e ▸ resolve_reported js o, fun h => reported_unique (resolve_reported js o) h⟩

/-- The checks are the values of the inventory's keys, in order, followed by unknown when the
inventory is uncertified or empty. -/
theorem checks_values (inv : Inventory κ ν) (js : List (Obligation κ ν × Result)) :
    ∃ vs, List.Forall₂ (Reported js) inv.keys vs ∧
      checksFor inv js = vs ++ if inv.certified = true ∧ inv.keys ≠ [] then [] else [.unknown] := by
  have values : ∀ l : List (Obligation κ ν), List.Forall₂ (Reported js) l (l.map (resolve js)) := by
    intro l
    induction l with
    | nil => exact .nil
    | cons o l ih => exact .cons (resolve_reported js o) ih
  refine ⟨_, values inv.keys, ?_⟩
  unfold checksFor
  congr 1
  by_cases c : inv.certified = true <;> by_cases e : inv.keys = [] <;> simp [c, e]

/-- A request's checks are endorsed exactly when its inventory is certified and nonempty and every
key has at least one judgment and only met judgments. -/
theorem checks_endorsed_iff (inv : Inventory κ ν) (js : List (Obligation κ ν × Result)) :
    Endorsed (checksFor inv js) ↔ AllMet inv js := by
  unfold checksFor AllMet Endorsed
  by_cases ok : (inv.certified && !inv.keys.isEmpty) = true
  · rw [ite_eq_left ok, List.append_nil]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
    constructor
    · rintro ⟨-, all⟩
      refine ⟨ok.1, ok.2, fun o m => ?_⟩
      rcases (resolve_iff js o _).mp (all (resolve js o) (List.mem_map_of_mem m)) with
        ⟨_, e⟩ | h | ⟨_, e⟩
      · cases e
      · exact h
      · cases e
    · rintro ⟨-, ne, all⟩
      refine ⟨by simpa using ne, fun c m => ?_⟩
      obtain ⟨o, mo, rfl⟩ := List.mem_map.mp m
      exact (resolve_iff js o _).mpr (.inr (.inl (all o mo)))
  · rw [ite_eq_right ok]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_and] at ok
    constructor
    · rintro ⟨-, all⟩
      exact absurd (all .unknown (by simp)) (by decide)
    · rintro ⟨c, ne, -⟩
      exact absurd ne (ok c)

/-- The checks read only the judgments of the inventory's keys: judgments of other visits,
operations, rules, or periods do not count. -/
theorem checks_exact (inv : Inventory κ ν) {js js' : List (Obligation κ ν × Result)}
    (same : ∀ o ∈ inv.keys, ∀ r, (o, r) ∈ js ↔ (o, r) ∈ js') :
    checksFor inv js = checksFor inv js' := by
  unfold checksFor
  congr 1
  apply List.map_congr_left
  intro o mem
  apply (resolve_iff js o _).mpr
  have h := resolve_reported js' o
  unfold Reported at h ⊢
  simp only [same o mem]
  exact h

end Values

/-! ## Monitors with a meaning -/

/-- A monitor with a meaning reports the meaning of its projected actual events. -/
theorem eval_meaning {m : Monitor α ε σ} {spec : List ε → Result} (mean : m.Meaning spec)
    (L : List α) : m.eval L = spec (L.filterMap m.project) := by
  obtain ⟨inv, i0, istep, iobs⟩ := mean
  unfold Monitor.eval Monitor.state
  apply iobs
  generalize L.filterMap m.project = es
  induction es using concat_induction with
  | nil => exact i0
  | concat es e ih =>
    rw [List.foldl_append]
    exact istep _ _ e ih

/-- The family's judgments are the meanings' judgments of the projected actual events. -/
theorem judgments_spec (is : List (Instance α ρ κ ν)) (L : List (Seen α ρ κ)) :
    judgments is L = specJudgments is L := by
  unfold judgments specJudgments
  apply List.map_congr_left
  intro i _
  rw [eval_meaning i.meaning]

/-- Two event lists with the same projection for every monitor give the same judgments. -/
theorem judgments_congr (is : List (Instance α ρ κ ν)) {L₁ L₂ : List (Seen α ρ κ)}
    (same : ∀ i ∈ is, L₁.filterMap i.monitor.project = L₂.filterMap i.monitor.project) :
    judgments is L₁ = judgments is L₂ := by
  unfold judgments
  apply List.map_congr_left
  intro i mem
  rw [Monitor.eval_congr i.monitor (same i mem)]

/-- Actual events outside every monitor's projection change no judgment, wherever they come. -/
theorem judgments_unrelated (is : List (Instance α ρ κ ν)) (u x w : List (Seen α ρ κ))
    (none : ∀ a ∈ x, ∀ i ∈ is, i.monitor.project a = none) :
    judgments is (u ++ x ++ w) = judgments is (u ++ w) := by
  apply judgments_congr
  intro i mem
  have : x.filterMap i.monitor.project = [] :=
    List.filterMap_eq_nil_iff.mpr fun a m => none a m i mem
  simp [List.filterMap_append, this]

/-- Actual events outside the projections of the monitors that answer the inventory's keys leave
the request's checks unchanged, wherever they come. -/
theorem checks_unrelated [DecidableEq κ] [DecidableEq ν] (is : List (Instance α ρ κ ν))
    (inv : Inventory κ ν) (u x w : List (Seen α ρ κ))
    (none : ∀ a ∈ x, ∀ i ∈ is, i.key ∈ inv.keys → i.monitor.project a = none) :
    checksFor inv (judgments is (u ++ x ++ w)) = checksFor inv (judgments is (u ++ w)) := by
  apply checks_exact
  intro o mem r
  have same : ∀ i ∈ is, i.key = o →
      i.monitor.eval (u ++ x ++ w) = i.monitor.eval (u ++ w) := by
    intro i mi e
    apply Monitor.eval_congr
    have : x.filterMap i.monitor.project = [] :=
      List.filterMap_eq_nil_iff.mpr fun a m => none a m i mi (e ▸ mem)
    simp [List.filterMap_append, this]
  simp only [judgments, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i, mi, e, rfl⟩
    exact ⟨i, mi, e, (same i mi e).symm⟩
  · rintro ⟨i, mi, e, rfl⟩
    exact ⟨i, mi, e, same i mi e⟩

/-! ## The host's runs -/

section Host
variable [DecidableEq ν]

theorem accepted_iff (r : Reply) :
    accepted r.code = true ↔ r = .recorded ∨ r = .granted ∨ r = .reconciled := by
  cases r
  case unendorsed w => cases w <;> decide
  all_goals decide

theorem propose_reply (bind : UInt64 → Visit Pair) (L : List (Record Pair UInt64)) (k : UInt64)
    (roster : List UInt64) (complete : Bool) (cs : List Result) :
    specReply bind L (.propose k roster complete cs) ≠ .recorded ∧
      specReply bind L (.propose k roster complete cs) ≠ .reconciled := by
  simp only [specReply]
  constructor <;> (repeat' split) <;> simp

theorem reconcile_reply (bind : UInt64 → Visit Pair) (L : List (Record Pair UInt64)) (k : UInt64)
    (cs : List Result) :
    specReply bind L (.reconcile k cs) ≠ .recorded ∧
      specReply bind L (.reconcile k cs) ≠ .granted := by
  simp only [specReply]
  constructor <;> (repeat' split) <;> simp

/-- The decision that the host takes from a reply code is the specification's decision. -/
theorem accepted_code (bind : UInt64 → Visit Pair) (L : List (Record Pair UInt64))
    (x : Input Pair UInt64) :
    accepted (specReply bind L x).code = decide (Allows bind L x) := by
  apply Bool.eq_iff_iff.mpr
  rw [accepted_iff, decide_eq_true_iff]
  cases x with
  | observe k o => simp [specReply, Allows]
  | notice r n => simp [specReply, Allows]
  | propose k roster complete cs =>
    rw [← specReply_propose]
    obtain ⟨a, b⟩ := propose_reply bind L k roster complete cs
    simp [a, b]
  | reconcile k cs =>
    rw [← specReply_reconcile]
    obtain ⟨a, b⟩ := reconcile_reply bind L k cs
    simp [a, b]

/-- On a ledger action, the host sends the input of the request, whose roster lists every key
recorded for the runway followed by the request's external keys, makes the calls of `Storage.call`,
and records the input with the decision of the reply. -/
theorem step_request (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (C : HostState α) {x : Console α ν} {q : Request Pair UInt64}
    (hq : x.request (judgments is C.seen) = some q) :
    C.step bind is x =
      ⟨C.seen ++ [.record ⟨q.input bind (recorded bind) (C.history bind),
          accepted (C.tables.call bind (q.input bind (recorded bind) (C.history bind))).2⟩],
        C.requests ++ [q],
        (C.tables.call bind (q.input bind (recorded bind) (C.history bind))).1⟩ := by
  cases x with
  | evidence a => cases hq
  | observe k o => cases hq; rfl
  | notice r n => cases hq; rfl
  | propose k ext complete inv => cases hq; rfl
  | reconcile k inv => cases hq; rfl

/-- On a ledger action, the host's history grows by the input of the request. -/
theorem history_step (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (C : HostState α) {x : Console α ν} {q : Request Pair UInt64}
    (hq : x.request (judgments is C.seen) = some q) :
    (C.step bind is x).history bind =
      C.history bind ++ [q.input bind (recorded bind) (C.history bind)] := by
  rw [step_request bind is C hq]
  exact build_snoc bind (recorded bind) C.requests q

theorem storage_run_snoc (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64))
    (x : Input Pair UInt64) :
    Storage.run bind (h ++ [x]) = ((Storage.run bind h).call bind x).1 := by
  simp [Storage.run, List.foldl_append]

/-- One recorded step keeps the agreement of the actual events' records with the ledger's records
of the history, and of the tables with the word run over it. -/
theorem record_step (bind : UInt64 → Visit Pair) {C C' : HostState α} (q : Request Pair UInt64)
    (recs : C.seen.filterMap Seen.record? = labels bind (C.history bind))
    (tabs : C.tables = Storage.run bind (C.history bind))
    (eq : C' = ⟨C.seen ++ [.record ⟨q.input bind (recorded bind) (C.history bind),
      accepted (C.tables.call bind (q.input bind (recorded bind) (C.history bind))).2⟩],
      C.requests ++ [q], (C.tables.call bind (q.input bind (recorded bind) (C.history bind))).1⟩) :
    C'.seen.filterMap Seen.record? = labels bind (C'.history bind) ∧
      C'.tables = Storage.run bind (C'.history bind) := by
  subst eq
  have hist : HostState.history bind ⟨C.seen ++ [.record ⟨q.input bind (recorded bind)
      (C.history bind), accepted (C.tables.call bind (q.input bind (recorded bind)
      (C.history bind))).2⟩], C.requests ++ [q], (C.tables.call bind (q.input bind (recorded bind)
      (C.history bind))).1⟩ = C.history bind ++ [q.input bind (recorded bind) (C.history bind)] :=
    build_snoc bind (recorded bind) C.requests q
  rw [hist, labels_snoc, storage_run_snoc, ← tabs]
  refine ⟨?_, rfl⟩
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Seen.record?, recs]
  rw [tabs, (call_step (storage_run bind _) _).1, step_reply (run_represents bind _),
    accepted_code]

/-- After any console steps, the records among the actual events are the ledger's records of the
host's history, with the decisions that the specification gives, and the tables are the word run
over that history. -/
theorem host_invariant (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (steps : List (Console α ν)) :
    (HostState.run bind is steps).seen.filterMap Seen.record? =
        labels bind ((HostState.run bind is steps).history bind) ∧
      (HostState.run bind is steps).tables =
        Storage.run bind ((HostState.run bind is steps).history bind) := by
  induction steps using concat_induction with
  | nil => exact ⟨rfl, rfl⟩
  | concat steps x ih =>
    have run_snoc : HostState.run bind is (steps ++ [x]) =
        (HostState.run bind is steps).step bind is x := by
      simp [HostState.run, List.foldl_append]
    rw [run_snoc]
    generalize HostState.run bind is steps = C at ih ⊢
    obtain ⟨recs, tabs⟩ := ih
    cases x with
    | evidence a =>
      refine ⟨?_, tabs⟩
      simp [HostState.step, List.filterMap_append, Seen.record?, recs, HostState.history]
    | observe k o => exact record_step bind (.observe k o) recs tabs rfl
    | notice r n => exact record_step bind (.notice r n) recs tabs rfl
    | propose k ext complete inv => exact record_step bind _ recs tabs rfl
    | reconcile k inv => exact record_step bind _ recs tabs rfl

/-! ## Connection to the actual calls -/

/-- The input of a proposal after the host state `C`, with its checks from the monitors. -/
abbrev proposeInput (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (C : HostState α) (k : UInt64) (ext : List UInt64) (complete : Bool)
    (inv : Inventory UInt64 ν) : Input Pair UInt64 :=
  (Request.propose k ext complete (checksFor inv (judgments is C.seen))).input bind (recorded bind)
    (C.history bind)

abbrev reconcileInput (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (C : HostState α) (k : UInt64) (inv : Inventory UInt64 ν) : Input Pair UInt64 :=
  (Request.reconcile k (checksFor inv (judgments is C.seen))).input bind (recorded bind)
    (C.history bind)

/-- Every run of the composite host, of any length and interleaving, over any family of monitors
with a meaning: (a) the actual WebAssembly calls of the host's history follow `Steps` from empty
tables, as `LedgerExport.hostSeries` states; (b) the records among the actual events and the tables
are those of that history; (c) the calls of the next proposal's input on the tables reply grant
exactly when the meanings' judgments meet its inventory, the visit is fresh, the roster is stated
complete, no visit holds the runway, and no visit of the runway has an open duty; and (d) the calls
of the next reconciliation's input reply reconciled exactly when the judgments meet its inventory
and the visit holds a grant or has an open duty.  The host's step on that proposal or
reconciliation makes these calls (`step_request`) and appends the input to the history
(`history_step`), so `Steps` of the longer run covers its actual calls. -/
def CompositeSeries (α ν : Type) [DecidableEq ν] (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (bind : UInt64 → Visit Pair)
    (is : List (Instance α Pair UInt64 ν)) (steps : List (Console α ν)),
    Steps mod env store bind Storage.empty [] ((HostState.run bind is steps).history bind) ∧
    (HostState.run bind is steps).seen.filterMap Seen.record? =
      labels bind ((HostState.run bind is steps).history bind) ∧
    (HostState.run bind is steps).tables =
      Storage.run bind ((HostState.run bind is steps).history bind) ∧
    (∀ k ext complete inv,
      ((HostState.run bind is steps).tables.call bind
          (proposeInput bind is (HostState.run bind is steps) k ext complete inv)).2 = 2 ↔
        AllMet inv (specJudgments is (HostState.run bind is steps).seen) ∧
        ¬ Used (labels bind ((HostState.run bind is steps).history bind)) k ∧ complete = true ∧
        ¬ Active bind (labels bind ((HostState.run bind is steps).history bind)) (bind k).runway ∧
        ∀ j, (bind j).runway = (bind k).runway →
          ¬ Open (labels bind ((HostState.run bind is steps).history bind)) j) ∧
    (∀ k inv,
      ((HostState.run bind is steps).tables.call bind
          (reconcileInput bind is (HostState.run bind is steps) k inv)).2 = 3 ↔
        AllMet inv (specJudgments is (HostState.run bind is steps).seen) ∧
        Outstanding (labels bind ((HostState.run bind is steps).history bind)) k)

theorem compositeSeries (α ν : Type) [DecidableEq ν] : CompositeSeries α ν compiled.module := by
  intro env store bind is steps
  obtain ⟨recs, tabs⟩ := host_invariant bind is steps
  generalize HostState.run bind is steps = C at recs tabs ⊢
  have hs := hostSeries env store bind (recorded bind) (enumerations_complete bind).1 C.requests
  refine ⟨hs.1, recs, tabs, fun k ext complete inv => ?_, fun k inv => ?_⟩
  · rw [tabs, proposeInput, HostState.history, hs.2 k ext complete,
      checks_endorsed_iff, judgments_spec]
    constructor
    · rintro ⟨u, c, e, a, o⟩
      exact ⟨e, u, c, a, o⟩
    · rintro ⟨e, u, c, a, o⟩
      exact ⟨u, c, e, a, o⟩
  · rw [tabs, (call_step (storage_run bind _) _).1, step_reply (run_represents bind _)]
    constructor
    · intro g
      have := (specReply_reconcile bind _ k _).mp (code_inj (b := Reply.reconciled) g)
      obtain ⟨o, e⟩ := this
      rw [checks_endorsed_iff, judgments_spec] at e
      exact ⟨e, o⟩
    · rintro ⟨e, o⟩
      have : specReply bind (labels bind (C.history bind)) (reconcileInput bind is C k inv) =
          .reconciled := by
        apply (specReply_reconcile bind _ k _).mpr
        refine ⟨o, ?_⟩
        rw [checks_endorsed_iff, judgments_spec]
        exact e
      rw [this]
      rfl

/-- A reconciliation of `k` changes no other visit's grant, duty, use, or stored slot word, and
changes the stored owner words of a runway only when they name `k` on `k`'s runway. -/
theorem release_isolation (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (steps : List (Console α ν)) (k : UInt64) (inv : Inventory UInt64 ν) :
    (∀ j, j ≠ k →
      (Holds (labels bind ((HostState.run bind is (steps ++ [.reconcile k inv])).history bind)) j ↔
          Holds (labels bind ((HostState.run bind is steps).history bind)) j) ∧
      (Open (labels bind ((HostState.run bind is (steps ++ [.reconcile k inv])).history bind)) j ↔
          Open (labels bind ((HostState.run bind is steps).history bind)) j) ∧
      (Used (labels bind ((HostState.run bind is (steps ++ [.reconcile k inv])).history bind)) j ↔
          Used (labels bind ((HostState.run bind is steps).history bind)) j) ∧
      (HostState.run bind is (steps ++ [.reconcile k inv])).tables.slot j =
        (HostState.run bind is steps).tables.slot j) ∧
    ∀ r, (HostState.run bind is (steps ++ [.reconcile k inv])).tables.owner r ≠
        (HostState.run bind is steps).tables.owner r →
      r = (bind k).runway ∧ (HostState.run bind is steps).tables.owner r = (1, k) := by
  have run_snoc : HostState.run bind is (steps ++ [.reconcile k inv]) =
      (HostState.run bind is steps).step bind is (.reconcile k inv) := by
    simp [HostState.run, List.foldl_append]
  rw [run_snoc]
  generalize HostState.run bind is steps = C
  refine ⟨fun j ne => ?_, fun r changed => ?_⟩
  · have fr := frame_records bind (C.history bind)
      (x := .reconcile k (checksFor inv (judgments is C.seen))) (k := j)
      (by simp [Input.subject, Ne.symm ne])
    simp only [HostState.step, Console.request, HostState.history, build_snoc, Request.input]
      at fr ⊢
    exact ⟨fr.1, fr.2.1, fr.2.2, by simp [Storage.call, put, ne]⟩
  · simp only [HostState.step, Console.request, Storage.call, Request.input, put] at changed ⊢
    split at changed
    · rename_i e
      subst e
      refine ⟨rfl, ?_⟩
      have := reconcile_owner_words (k := k) (held := (C.tables.owner (bind k).runway).1)
        (owner := (C.tables.owner (bind k).runway).2) (slot := C.tables.slot k)
        (acc := checksWord (checksFor inv (judgments is C.seen))) changed
      exact Prod.ext this.1 this.2
    · exact absurd rfl changed

/-- Over every run of the composite host, at most one visit holds each runway, and a duty that
coexists with a grant on its runway was closed at the grant and opened after it. -/
theorem host_exclusion (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (steps : List (Console α ν)) :
    (∀ j k, Holds (labels bind ((HostState.run bind is steps).history bind)) j →
      Holds (labels bind ((HostState.run bind is steps).history bind)) k →
      (bind j).runway = (bind k).runway → j = k) ∧
    ∀ j k, Holds (labels bind ((HostState.run bind is steps).history bind)) k →
      Open (labels bind ((HostState.run bind is steps).history bind)) j →
      (bind j).runway = (bind k).runway →
      ∃ u y w, labels bind ((HostState.run bind is steps).history bind) = u ++ y :: w ∧
        Granted k y ∧ ¬ Open u j ∧ (∀ z ∈ w, ¬ Released k z) ∧ ∃ z ∈ w, Opening j z :=
  ⟨fun _ _ hj hk same => exclusive bind _ hj hk same,
    fun _ _ hk oj same => build_duty_after_grant bind (enumerations_complete bind).1 _ hk oj same⟩

end Host

end Demos.ATC.Composite
