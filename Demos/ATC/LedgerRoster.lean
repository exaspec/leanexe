module

public import Demos.ATC.LedgerProof

@[expose] public section

/-! The host's roster.  At every proposal the host lists every visit key that it ever recorded for
the proposal's runway, in any order and with any repetition, and appends any keys from an external
inventory, which can add keys and never removes one.  The completeness word is the separate claim
about information outside the record: an absent or untrusted external inventory gives `false`, and
then no proposal is granted, whatever the record holds (`incomplete_refused`).

A builder that makes every proposal's roster in this way, from requests that carry only the
external keys, covers every runway at every proposal for any history (`build_covers`), so the
listed condition of a grant is the condition over every visit of the runway
(`build_grant_iff`), and a duty that coexists with a grant was opened after it
(`build_duty_after_grant`).  The record keys include every opening observation, granted or not,
and a closure removes none.  A roster that omits a recorded visit with an open duty gives up this
guarantee, as `Demos.ATC.Ledger.Cases.roster_trust` shows. -/

namespace Demos.ATC.Ledger

variable {ρ κ : Type}

/-- Every key of a history, in order of its inputs, repetitions included. -/
def keysOf (h : List (Input ρ κ)) : List κ := h.filterMap Input.subject

/-- The distinct elements of a list, in order of first occurrence. -/
def dedup {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} (l : List α) : x ∈ dedup l ↔ x ∈ l := by
  have gen : ∀ acc : List α, x ∈ l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc ↔
      x ∈ acc ∨ x ∈ l := by
    induction l with
    | nil => simp
    | cons y l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      split
      · rename_i m
        simp only [List.mem_cons]
        constructor
        · rintro (a | b)
          · exact .inl a
          · exact .inr (.inr b)
        · rintro (a | rfl | b)
          · exact .inl a
          · exact .inl m
          · exact .inr b
      · simp [or_assoc]
  unfold dedup
  simpa using gen []

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  have gen : ∀ acc : List α, acc.Nodup →
      (l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).Nodup := by
    induction l with
    | nil => exact fun _ n => n
    | cons y l ih =>
      intro acc n
      simp only [List.foldl_cons]
      apply ih
      split
      · exact n
      · rename_i m
        refine List.nodup_append.mpr ⟨n, by simp, ?_⟩
        simp only [List.mem_singleton]
        intro a ha b hb e
        subst hb
        subst e
        exact m ha
  exact gen [] List.nodup_nil

variable [DecidableEq ρ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- A roster's tally depends only on the keys it lists, not on their order or repetition. -/
theorem tally_members (bind : κ → Visit ρ) (st : State ρ κ) (r : ρ) {roster₁ roster₂ : List κ}
    (same : ∀ j, j ∈ roster₁ ↔ j ∈ roster₂) (complete : Bool) :
    st.tally bind r roster₁ complete = st.tally bind r roster₂ complete := by
  have c₁ := tally_complete bind st r roster₁ complete
  have c₂ := tally_complete bind st r roster₂ complete
  have d : (st.tally bind r roster₁ complete).duty = (st.tally bind r roster₂ complete).duty := by
    apply Bool.eq_iff_iff.mpr
    rw [tally_duty, tally_duty]
    simp only [same]
  cases e₁ : st.tally bind r roster₁ complete
  cases e₂ : st.tally bind r roster₂ complete
  rw [e₁, e₂] at d
  rw [e₁] at c₁
  rw [e₂] at c₂
  simp_all

omit [DecidableEq κ] in
/-- Every key of runway `r` in a history is among the history's keys. -/
theorem seen_keys {bind : κ → Visit ρ} {r : ρ} {h : List (Input ρ κ)} {j : κ}
    (m : j ∈ seenOn bind r h) : j ∈ keysOf h := by
  simp only [seenOn, List.mem_filter] at m
  exact m.1

/-- The host's rosters cover the runway after any history, with any external keys: every key it
recorded for the runway, every key of the history, and the distinct keys of either. -/
theorem roster_covers (bind : κ → Visit ρ) (h : List (Input ρ κ)) (r : ρ) (ext : List κ) :
    Covers bind (labels bind h) r (seenOn bind r h ++ ext) ∧
      Covers bind (labels bind h) r (keysOf h ++ ext) ∧
      Covers bind (labels bind h) r (dedup (seenOn bind r h ++ ext)) ∧
      Covers bind (labels bind h) r (dedup (keysOf h ++ ext)) := by
  refine ⟨covers_seen bind r h fun j m => ?_, covers_seen bind r h fun j m => ?_,
    covers_seen bind r h fun j m => ?_, covers_seen bind r h fun j m => ?_⟩
  · exact List.mem_append_left _ m
  · exact List.mem_append_left _ (seen_keys m)
  · exact (mem_dedup _).mpr (List.mem_append_left _ m)
  · exact (mem_dedup _).mpr (List.mem_append_left _ (seen_keys m))

/-- A proposal stated incomplete is never granted, whatever its roster. -/
theorem incomplete_refused (bind : κ → Visit ρ) (L : List (Record ρ κ)) (k : κ) (roster : List κ)
    (cs : List Result) : specReply bind L (.propose k roster false cs) ≠ .granted := by
  rw [Ne, specReply_propose]
  rintro ⟨-, c, -⟩
  cases c

/-! ## The host's builder -/

/-- A request of the host: a proposal carries only the external keys and the completeness claim
about the information outside the record. -/
inductive Request (ρ κ : Type) where
  | observe (k : κ) (o : Observation)
  | propose (k : κ) (external : List κ) (complete : Bool) (checks : List Result)
  | reconcile (k : κ) (checks : List Result)
  | notice (r : ρ) (n : Notice)
  deriving DecidableEq, Repr

/-- How the host lists a runway's keys after a history, with the external keys. -/
abbrev Enumeration (ρ κ : Type) := List (Input ρ κ) → ρ → List κ → List κ

/-- The enumeration lists every key that the history recorded for the runway. -/
def Enumeration.Complete (bind : κ → Visit ρ) (e : Enumeration ρ κ) : Prop :=
  ∀ h r ext, ∀ j ∈ seenOn bind r h, j ∈ e h r ext

def recorded (bind : κ → Visit ρ) : Enumeration ρ κ := fun h r ext => seenOn bind r h ++ ext
def allKeys : Enumeration ρ κ := fun h _ ext => keysOf h ++ ext
def distinct (bind : κ → Visit ρ) : Enumeration ρ κ := fun h r ext => dedup (seenOn bind r h ++ ext)

theorem enumerations_complete (bind : κ → Visit ρ) :
    (recorded bind).Complete bind ∧ (allKeys (ρ := ρ)).Complete bind ∧
      (distinct bind).Complete bind :=
  ⟨fun _ _ _ _ m => List.mem_append_left _ m,
    fun _ _ _ _ m => List.mem_append_left _ (seen_keys m),
    fun _ _ _ _ m => (mem_dedup _).mpr (List.mem_append_left _ m)⟩

def Request.input (bind : κ → Visit ρ) (e : Enumeration ρ κ) (h : List (Input ρ κ)) :
    Request ρ κ → Input ρ κ
  | .observe k o => .observe k o
  | .propose k ext complete cs => .propose k (e h (bind k).runway ext) complete cs
  | .reconcile k cs => .reconcile k cs
  | .notice r n => .notice r n

/-- The history that the host builds from its requests. -/
def build (bind : κ → Visit ρ) (e : Enumeration ρ κ) (rs : List (Request ρ κ)) :
    List (Input ρ κ) :=
  rs.foldl (fun h q => h ++ [q.input bind e h]) []

omit [DecidableEq ρ] [DecidableEq κ] in
theorem build_snoc (bind : κ → Visit ρ) (e : Enumeration ρ κ) (rs : List (Request ρ κ))
    (q : Request ρ κ) :
    build bind e (rs ++ [q]) = build bind e rs ++ [q.input bind e (build bind e rs)] := by
  simp [build, List.foldl_append]

/-- Every proposal of a history lists every key recorded for its runway before it. -/
def HostRosters (bind : κ → Visit ρ) (h : List (Input ρ κ)) : Prop :=
  ∀ g k roster complete cs t, h = g ++ .propose k roster complete cs :: t →
    ∀ j ∈ seenOn bind (bind k).runway g, j ∈ roster

omit [DecidableEq κ] in
/-- A complete enumeration gives every proposal of the built history a roster that lists every
key recorded for its runway, for any requests of any length. -/
theorem build_rosters (bind : κ → Visit ρ) {e : Enumeration ρ κ} (ce : e.Complete bind)
    (rs : List (Request ρ κ)) : HostRosters bind (build bind e rs) := by
  induction rs using concat_induction with
  | nil =>
    intro g k roster complete cs t eq
    cases g <;> simp [build] at eq
  | concat rs q ih =>
    intro g k roster complete cs t eq j m
    have last : g = build bind e rs →
        q.input bind e (build bind e rs) = .propose k roster complete cs → j ∈ roster := by
      intro eg ex
      subst eg
      cases q <;> simp only [Request.input, reduceCtorEq, Input.propose.injEq] at ex
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ex
      exact ce _ _ _ _ m
    rw [build_snoc] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at e1 e2
        exact last e1 e2.1
      | cons x a'' =>
        obtain ⟨-, e2'⟩ := List.cons.inj e2
        simp at e2'
    · cases c' with
      | nil =>
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at e1 e2
        exact last e1.symm e2.1.symm
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at e2
        obtain ⟨rfl, -⟩ := e2
        exact ih g k roster complete cs c'' e1 j m

/-- In such a history every proposal's roster covers its runway. -/
theorem rosters_cover {bind : κ → Visit ρ} {h : List (Input ρ κ)} (hr : HostRosters bind h)
    {g t : List (Input ρ κ)} {k : κ} {roster : List κ} {complete : Bool} {cs : List Result}
    (eq : h = g ++ .propose k roster complete cs :: t) :
    Covers bind (labels bind g) (bind k).runway roster :=
  covers_seen bind _ g (hr g k roster complete cs t eq)

theorem build_covers (bind : κ → Visit ρ) {e : Enumeration ρ κ} (ce : e.Complete bind)
    (rs : List (Request ρ κ)) {g t : List (Input ρ κ)} {k : κ} {roster : List κ}
    {complete : Bool} {cs : List Result}
    (eq : build bind e rs = g ++ .propose k roster complete cs :: t) :
    Covers bind (labels bind g) (bind k).runway roster :=
  rosters_cover (build_rosters bind ce rs) eq

/-- With the host's roster, a proposal is granted exactly when the visit is fresh, the
completeness claim holds, the checks are endorsed, no visit holds the runway, and no visit of the
runway has an open duty. -/
theorem build_grant_iff (bind : κ → Visit ρ) {e : Enumeration ρ κ} (ce : e.Complete bind)
    (h : List (Input ρ κ)) (k : κ) (ext : List κ) (complete : Bool) (cs : List Result) :
    specReply bind (labels bind h) (Request.propose k ext complete cs |>.input bind e h) =
        .granted ↔
      ¬ Used (labels bind h) k ∧ complete = true ∧ Endorsed cs ∧
        ¬ Active bind (labels bind h) (bind k).runway ∧
        ∀ j, (bind j).runway = (bind k).runway → ¬ Open (labels bind h) j := by
  rw [Request.input, specReply_propose]
  have cover := covers_seen bind (bind k).runway h (ce h (bind k).runway ext)
  simp only [Allows, roster_clear_iff cover]

/-- In a built history, a duty that coexists with a grant on its runway was closed at the grant
and opened after it, for any requests. -/
theorem build_duty_after_grant (bind : κ → Visit ρ) {e : Enumeration ρ κ} (ce : e.Complete bind)
    (rs : List (Request ρ κ)) {j k : κ} (hk : Holds (labels bind (build bind e rs)) k)
    (oj : Open (labels bind (build bind e rs)) j) (same : (bind j).runway = (bind k).runway) :
    ∃ u y w, labels bind (build bind e rs) = u ++ y :: w ∧ Granted k y ∧ ¬ Open u j ∧
      (∀ z ∈ w, ¬ Released k z) ∧ ∃ z ∈ w, Opening j z :=
  duty_after_grant bind _ (fun _ _ _ _ _ eq => build_covers bind ce rs eq) hk oj same

end Demos.ATC.Ledger
