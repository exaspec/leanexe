module

public import Demos.ATC.LedgerProof

@[expose] public section

/-! The external monitors and the host's computations, apart from the ledger's rules.

A monitor is deterministic and reads only the events that its projection takes from the stream,
so its result after a stream depends only on its projected history (`Monitor.eval_congr`).  The
host turns each item of a stream into at most one ledger action and, for a proposal or a
reconciliation, evaluates every requirement that applies to the visit on the items before the item
(`Host.input`).  The ledger then runs on the inputs that the host made (`Host.inputs`), so every
result of `Demos.ATC.Ledger` applies to them (`host_exact`).  A grant or a reconciliation through
the host holds exactly when the specification's conditions hold with every requirement of the
visit met on the items before the action (`host_grant_iff`, `host_release_iff`).

The host projects the stream for each runway `r` by a test `keep` on items (`Local`): every item
whose action concerns runway `r` passes the test, and every requirement of a visit of `r` reads only
items that pass it.  A monitor of one visit, or of the members of a group on `r`, whose projection
takes events only from items that pass the test, meets the second condition (`Monitor.within`).
Under these conditions the replies to the actions of runway `r` depend only on the items of
runway `r`, in every interleaving with other runways (`host_runway`). -/

namespace Demos.ATC.Ledger

variable {α ε σ ρ κ : Type}

/-- A deterministic monitor over a stream of items `α`. -/
structure Monitor (α ε σ : Type) where
  project : α → Option ε
  start : σ
  step : σ → ε → σ
  result : σ → Result

/-- The monitor's state after a stream: its step over the projected events. -/
def Monitor.state (m : Monitor α ε σ) (h : List α) : σ :=
  (h.filterMap m.project).foldl m.step m.start

def Monitor.eval (m : Monitor α ε σ) (h : List α) : Result := m.result (m.state h)

/-- A requirement of an action: a result computed from the items before the action. -/
abbrev Requirement (α : Type) := List α → Result

/-- The requirement reads only the items that `keep` accepts. -/
def Requirement.Within (keep : α → Bool) (f : Requirement α) : Prop :=
  ∀ h₁ h₂ : List α, h₁.filter keep = h₂.filter keep → f h₁ = f h₂

theorem Monitor.eval_congr (m : Monitor α ε σ) {h₁ h₂ : List α}
    (same : h₁.filterMap m.project = h₂.filterMap m.project) : m.eval h₁ = m.eval h₂ := by
  simp only [Monitor.eval, Monitor.state, same]

/-- An item outside the projection leaves the monitor's state. -/
theorem Monitor.state_skip (m : Monitor α ε σ) (h : List α) {a : α} (none : m.project a = none) :
    m.state (h ++ [a]) = m.state h := by
  simp [Monitor.state, List.filterMap_append, none]

/-- An item inside the projection takes one step. -/
theorem Monitor.state_take (m : Monitor α ε σ) (h : List α) {a : α} {e : ε}
    (some : m.project a = some e) : m.state (h ++ [a]) = m.step (m.state h) e := by
  simp [Monitor.state, List.filterMap_append, some, List.foldl_append]

theorem filterMap_filter {p : α → Option ε} (keep : α → Bool)
    (sees : ∀ a, (p a).isSome = true → keep a = true) (h : List α) :
    h.filterMap p = (h.filter keep).filterMap p := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    by_cases k : keep a = true
    · simp [k, List.filterMap_cons, ih]
    · have none : p a = none := by
        cases e : p a with
        | none => rfl
        | some _ => exact absurd (sees a (by simp [e])) k
      simp [k, none, ih]

/-- A monitor whose projection takes events only from items that `keep` accepts reads only those
items. -/
theorem Monitor.within (m : Monitor α ε σ) (keep : α → Bool)
    (sees : ∀ a, (m.project a).isSome = true → keep a = true) :
    Requirement.Within keep m.eval := by
  intro h₁ h₂ same
  apply m.eval_congr
  rw [filterMap_filter keep sees h₁, filterMap_filter keep sees h₂, same]

/-- The action that an item asks of the ledger, before the host attaches the results of the
requirements. -/
inductive Action (ρ κ : Type) where
  | observe (k : κ) (o : Observation)
  | propose (k : κ) (roster : List κ) (complete : Bool)
  | reconcile (k : κ)
  | notice (r : ρ) (n : Notice)
  deriving DecidableEq, Repr

def Action.runway (bind : κ → Visit ρ) : Action ρ κ → ρ
  | .observe k _ | .propose k .. | .reconcile k => (bind k).runway
  | .notice r _ => r

/-- The host: the action of each item, and the requirements of each visit's grant and release. -/
structure Host (α ρ κ : Type) where
  action : α → Option (Action ρ κ)
  grantNeeds : κ → List (Requirement α)
  releaseNeeds : κ → List (Requirement α)

/-- The ledger input for an action after the items `h`: the results of every requirement of the
visit, evaluated on `h`. -/
def Host.input (H : Host α ρ κ) (h : List α) : Action ρ κ → Input ρ κ
  | .observe k o => .observe k o
  | .propose k roster complete => .propose k roster complete ((H.grantNeeds k).map fun f => f h)
  | .reconcile k => .reconcile k ((H.releaseNeeds k).map fun f => f h)
  | .notice r n => .notice r n

/-- The ledger inputs of a stream. -/
def Host.inputs (H : Host α ρ κ) (h : List α) : List (Input ρ κ) :=
  (h.foldl (fun (acc : List α × List (Input ρ κ)) a =>
    (acc.1 ++ [a], acc.2 ++ ((H.action a).map (H.input acc.1)).toList)) ([], [])).2

theorem Host.inputs_snoc (H : Host α ρ κ) (h : List α) (a : α) :
    H.inputs (h ++ [a]) = H.inputs h ++ ((H.action a).map (H.input h)).toList := by
  have fst : ∀ h : List α, (h.foldl (fun (acc : List α × List (Input ρ κ)) a =>
      (acc.1 ++ [a], acc.2 ++ ((H.action a).map (H.input acc.1)).toList)) ([], [])).1 = h := by
    intro h
    induction h using concat_induction with
    | nil => rfl
    | concat h a ih => simp [List.foldl_append, ih]
  simp only [Host.inputs, List.foldl_append, List.foldl_cons, List.foldl_nil, fst]

theorem Host.input_runway (bind : κ → Visit ρ) (H : Host α ρ κ) (h : List α) (act : Action ρ κ) :
    (H.input h act).runway bind = act.runway bind := by
  cases act <;> rfl

/-- The ledger fed by a host replies to every action as the specification does, with the checks
that the requirements give at that point of the stream. -/
theorem host_exact [DecidableEq ρ] [DecidableEq κ] (bind : κ → Visit ρ) (H : Host α ρ κ)
    (h : List α) (act : Action ρ κ) :
    reply bind (H.inputs h) (H.input h act) =
      specReply bind (labels bind (H.inputs h)) (H.input h act) :=
  reply_exact bind _ _

/-- A grant through the host: the specification's conditions, with the requirement list nonempty
and every requirement met on the items before the action. -/
theorem host_grant_iff [DecidableEq ρ] [DecidableEq κ] (bind : κ → Visit ρ) (H : Host α ρ κ)
    (h : List α) (k : κ) (roster : List κ) (complete : Bool) :
    reply bind (H.inputs h) (H.input h (.propose k roster complete)) = .granted ↔
      ¬ Used (labels bind (H.inputs h)) k ∧ complete = true ∧ H.grantNeeds k ≠ [] ∧
        (∀ f ∈ H.grantNeeds k, f h = .met) ∧
        ¬ Active bind (labels bind (H.inputs h)) (bind k).runway ∧
        RosterClear bind (labels bind (H.inputs h)) (bind k).runway roster := by
  rw [reply_exact, Host.input, specReply_propose]
  simp only [Allows, Endorsed, ne_eq, List.map_eq_nil_iff, List.forall_mem_map, and_assoc]

/-- A reconciliation through the host: an open item of the visit, with the requirement list
nonempty and every requirement met on the items before the action. -/
theorem host_release_iff [DecidableEq ρ] [DecidableEq κ] (bind : κ → Visit ρ) (H : Host α ρ κ)
    (h : List α) (k : κ) :
    reply bind (H.inputs h) (H.input h (.reconcile k)) = .reconciled ↔
      Outstanding (labels bind (H.inputs h)) k ∧ H.releaseNeeds k ≠ [] ∧
        ∀ f ∈ H.releaseNeeds k, f h = .met := by
  rw [reply_exact, Host.input, specReply_reconcile]
  simp only [Allows, Endorsed, ne_eq, List.map_eq_nil_iff, List.forall_mem_map]

/-- The host's projection for runway `r`: the items of its actions and everything that its
visits' requirements read pass `keep`. -/
structure Local (bind : κ → Visit ρ) (H : Host α ρ κ) (r : ρ) (keep : α → Bool) : Prop where
  action : ∀ a act, H.action a = some act → act.runway bind = r → keep a = true
  grant : ∀ k, (bind k).runway = r → ∀ f ∈ H.grantNeeds k, Requirement.Within keep f
  release : ∀ k, (bind k).runway = r → ∀ f ∈ H.releaseNeeds k, Requirement.Within keep f

theorem Local.input {bind : κ → Visit ρ} {H : Host α ρ κ} {r : ρ} {keep : α → Bool}
    (loc : Local bind H r keep) {act : Action ρ κ} (on : act.runway bind = r) (h : List α) :
    H.input h act = H.input (h.filter keep) act := by
  have same : h.filter keep = (h.filter keep).filter keep := by simp [List.filter_filter]
  cases act with
  | observe k o => rfl
  | notice r' n => rfl
  | propose k roster complete =>
    simp only [Host.input, Input.propose.injEq, true_and]
    apply List.map_congr_left
    intro f mem
    exact loc.grant k on f mem _ _ same
  | reconcile k =>
    simp only [Host.input, Input.reconcile.injEq, true_and]
    apply List.map_congr_left
    intro f mem
    exact loc.release k on f mem _ _ same

/-- The inputs of runway `r` that a host makes from a stream are those that it makes from the
stream's items that pass `keep`. -/
theorem Local.inputs [DecidableEq ρ] {bind : κ → Visit ρ} {H : Host α ρ κ} {r : ρ}
    {keep : α → Bool} (loc : Local bind H r keep) (h : List α) :
    onRunway bind r (H.inputs h) = onRunway bind r (H.inputs (h.filter keep)) := by
  induction h using concat_induction with
  | nil => rfl
  | concat h a ih =>
    rw [H.inputs_snoc, onRunway, List.filter_append, ← onRunway, ih, List.filter_append]
    by_cases k : keep a = true
    · simp only [List.filter_cons, k, ↓reduceIte, List.filter_nil, H.inputs_snoc, onRunway,
        List.filter_append]
      congr 1
      cases e : H.action a with
      | none => rfl
      | some act =>
        simp only [Option.map_some, Option.toList_some, List.filter_cons, List.filter_nil,
          H.input_runway]
        by_cases on : act.runway bind = r
        · simp [on, loc.input on h]
        · simp [on]
    · simp only [List.filter_cons, k, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
      cases e : H.action a with
      | none => simp
      | some act =>
        have off : act.runway bind ≠ r := fun on => k (loc.action a act e on)
        simp [H.input_runway, off]

/-- The replies to the actions of runway `r` depend only on the stream's items that pass `keep`,
in every interleaving with items of other runways. -/
theorem host_runway [DecidableEq ρ] [DecidableEq κ] (bind : κ → Visit ρ) (H : Host α ρ κ) {r : ρ}
    {keep : α → Bool} (loc : Local bind H r keep) {h₁ h₂ : List α}
    (same : h₁.filter keep = h₂.filter keep) {act : Action ρ κ} (on : act.runway bind = r) :
    reply bind (H.inputs h₁) (H.input h₁ act) = reply bind (H.inputs h₂) (H.input h₂ act) := by
  have input : H.input h₁ act = H.input h₂ act := by
    rw [loc.input on h₁, loc.input on h₂, same]
  have on' : (H.input h₁ act).runway bind = r := by rw [H.input_runway, on]
  rw [input] at on' ⊢
  rw [reply_runway bind _ on', reply_runway bind (H.inputs h₂) on', loc.inputs h₁, loc.inputs h₂,
    same]

end Demos.ATC.Ledger
