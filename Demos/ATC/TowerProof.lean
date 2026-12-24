module

public import Demos.ATC.Tower

@[expose] public section

/-! The checker agrees with the specification after every history, in both directions: the
authority status, the exclusion test, the ledger's test, each movement's duty, occupancy,
sighting, position evidence, responsibility, control, and contradictions, and the reply to
every proposed grant. -/

namespace Demos.ATC.Tower

open Issued (Visit Fact concat_induction)

variable {κ : Type}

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

theorem split_at_concat {α : Type} {l : List α} {e c : α} {P : List α → List α → Prop} :
    (∃ b a, l ++ [e] = b ++ c :: a ∧ P b a) ↔
      (∃ b a, l = b ++ c :: a ∧ P b (a ++ [e])) ∨ (e = c ∧ P l []) := by
  have := split_concat (l := l) (e := e) (P := fun b x a => x = c ∧ P b a)
  constructor
  · rintro ⟨b, a, eq, p⟩
    rcases this.mp ⟨b, c, a, eq, rfl, p⟩ with ⟨b', x, a', eq', rfl, p'⟩ | ⟨eq', p'⟩
    · exact .inl ⟨b', a', eq', p'⟩
    · exact .inr ⟨eq', p'⟩
  · rintro (⟨b, a, eq, p⟩ | ⟨rfl, p⟩)
    · obtain ⟨b', x, a', eq', rfl, p'⟩ := this.mpr (.inl ⟨b, c, a, eq, rfl, p⟩)
      exact ⟨b', a', eq', p'⟩
    · obtain ⟨b', x, a', eq', rfl, p'⟩ := this.mpr (.inr ⟨rfl, p⟩)
      exact ⟨b', a', eq', p'⟩

theorem forall_concat {α : Type} {a : List α} {e : α} {P : α → Prop} :
    (∀ y ∈ a ++ [e], P y) ↔ (∀ y ∈ a, P y) ∧ P e := by
  simp [or_imp, forall_and]

/-- A list split at a transition `t` and at a later-free event `y` puts `y` after `t`. -/
theorem after_last {α : Type} {P : α → Prop} {b₁ a₁ h g : List α} {y t : α}
    (eq : b₁ ++ y :: a₁ = h ++ t :: g) (free : ∀ e ∈ a₁, ¬ P e) (pt : P t) (py : ¬ P y) :
    y ∈ g := by
  rcases List.append_eq_append_iff.mp eq with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · cases c with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj rest
      exact absurd pt py
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd pt (free t (by simp))
  · cases c with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj rest
      exact absurd pt py
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      simp

/-! Service. -/

theorem serviceOn_concat (h : List (Event κ)) (e : Event κ) :
    ServiceOn (h ++ [e]) ↔ e = .service .restored ∨ (ServiceOn h ∧ ¬ Transition e) := by
  unfold ServiceOn
  rw [split_at_concat]
  simp only [forall_concat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, a, eq, all, t⟩ | e)
    · exact .inr ⟨⟨b, a, eq, all⟩, t⟩
    · exact .inl e
  · rintro (e | ⟨⟨b, a, eq, all⟩, t⟩)
    · exact .inr e
    · exact .inl ⟨b, a, eq, all, t⟩

theorem lost_concat (h : List (Event κ)) (e : Event κ) :
    Lost (h ++ [e]) ↔ e = .service .lost ∨ (Lost h ∧ ¬ Transition e) := by
  unfold Lost
  rw [split_at_concat]
  simp only [forall_concat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, a, eq, all, t⟩ | e)
    · exact .inr ⟨⟨b, a, eq, all⟩, t⟩
    · exact .inl e
  · rintro (e | ⟨⟨b, a, eq, all⟩, t⟩)
    · exact .inr e
    · exact .inl ⟨b, a, eq, all, t⟩

theorem serviceOn_append (h g : List (Event κ)) (free : ∀ e ∈ g, ¬ Transition e) :
    ServiceOn (h ++ g) ↔ ServiceOn h := by
  induction g using concat_induction with
  | nil => simp
  | concat g e ih =>
    rw [forall_concat] at free
    rw [← List.append_assoc, serviceOn_concat, ih free.1]
    constructor
    · rintro (rfl | ⟨on, _⟩)
      · exact absurd trivial free.2
      · exact on
    · exact fun on => .inr ⟨on, free.2⟩

theorem not_on_lost {h : List (Event κ)} (on : ServiceOn h) : ¬ Lost h := by
  obtain ⟨b, a, eq, free⟩ := on
  rintro ⟨b', a', eq', free'⟩
  rw [eq] at eq'
  rcases List.append_eq_append_iff.mp eq' with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · cases c with
    | nil => cases List.cons.inj rest |>.1
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact free (.service .lost) (List.mem_append.mpr (.inr (List.mem_cons_self ..))) trivial
  · cases c with
    | nil => cases List.cons.inj rest |>.1
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact free' (.service .restored) (List.mem_append.mpr (.inr (List.mem_cons_self ..))) trivial

/-! Occupancy and position evidence. -/

theorem occupying_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Occupying (h ++ [e]) v ↔
      e = .move ⟨v, .entered⟩ ∨ (Occupying h v ∧ e ≠ .move ⟨v, .clear⟩) := by
  unfold Occupying
  rw [split_at_concat]
  simp only [List.mem_append, List.mem_singleton, not_or, List.not_mem_nil, not_false_eq_true,
    and_true]
  constructor
  · rintro (⟨b, a, eq, n, ne⟩ | e)
    · exact .inr ⟨⟨b, a, eq, n⟩, fun x => ne x.symm⟩
    · exact .inl e
  · rintro (e | ⟨⟨b, a, eq, n⟩, ne⟩)
    · exact .inr e
    · exact .inl ⟨b, a, eq, n, fun x => ne x.symm⟩

theorem located_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Located (h ++ [e]) v ↔ (e = .located v ∧ ServiceOn h) ∨
      (Located h v ∧ ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ Observes v e) := by
  unfold Located
  rw [split_at_concat]
  simp only [forall_concat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, a, eq, on, all, t⟩ | ⟨e, on⟩)
    · exact .inr ⟨⟨b, a, eq, on, all⟩, t⟩
    · exact .inl ⟨e, on⟩
  · rintro (⟨e, on⟩ | ⟨⟨b, a, eq, on, all⟩, t⟩)
    · exact .inr ⟨e, on⟩
    · exact .inl ⟨b, a, eq, on, all, t⟩

theorem located_on {h : List (Event κ)} {v : Visit κ} (l : Located h v) : ServiceOn h := by
  obtain ⟨b, a, rfl, on, all⟩ := l
  rw [show b ++ Event.located v :: a = (b ++ [.located v]) ++ a by simp,
    serviceOn_append _ _ fun e m => (all e m).1, serviceOn_concat]
  exact .inr ⟨on, id⟩

/-- A split of `l ++ [e]` at an event of a family indexed by `β`. -/
theorem split_of_concat {α β : Type} {l : List α} {e : α} {f : β → α}
    {P : List α → β → List α → Prop} :
    (∃ b y a, l ++ [e] = b ++ f y :: a ∧ P b y a) ↔
      (∃ b y a, l = b ++ f y :: a ∧ P b y (a ++ [e])) ∨ (∃ y, e = f y ∧ P l y []) := by
  have := split_concat (l := l) (e := e) (P := fun b x a => ∃ y, x = f y ∧ P b y a)
  constructor
  · rintro ⟨b, y, a, eq, p⟩
    rcases this.mp ⟨b, f y, a, eq, y, rfl, p⟩ with ⟨b', x, a', eq', y', rfl, p'⟩ | ⟨y', eq', p'⟩
    · exact .inl ⟨b', y', a', eq', p'⟩
    · exact .inr ⟨y', eq', p'⟩
  · rintro (⟨b, y, a, eq, p⟩ | ⟨y, eq, p⟩)
    · obtain ⟨b', x, a', eq', y', rfl, p'⟩ := this.mpr (.inl ⟨b, f y, a, eq, y, rfl, p⟩)
      exact ⟨b', y', a', eq', p'⟩
    · obtain ⟨b', x, a', eq', y', rfl, p'⟩ := this.mpr (.inr ⟨y, eq, p⟩)
      exact ⟨b', y', a', eq', p'⟩

/-! Control. -/

/-- The latest effective control transfer of the movement names `p`. -/
def LatestEffective (h : List (Event κ)) (v : Visit κ) (p : Position) : Prop :=
  ∃ b a, h = b ++ .transfer v p .effective :: a ∧ ∀ e ∈ a, ¬ EffectiveOf v e

theorem uncertain_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Uncertain (h ++ [e]) v ↔ (∃ p, e = .transfer v p .uncertain) ∨
      (Uncertain h v ∧ ¬ TransferOf v e) := by
  unfold Uncertain
  rw [split_of_concat (f := fun p => Event.transfer v p .uncertain)
    (P := fun _ _ a => ∀ y ∈ a, ¬ TransferOf v y)]
  simp only [forall_concat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, p, a, eq, all, t⟩ | ⟨p, eq⟩)
    · exact .inr ⟨⟨b, p, a, eq, all⟩, t⟩
    · exact .inl ⟨p, eq⟩
  · rintro (⟨p, eq⟩ | ⟨⟨b, p, a, eq, all⟩, t⟩)
    · exact .inr ⟨p, eq⟩
    · exact .inl ⟨b, p, a, eq, all, t⟩

theorem latestEffective_concat (h : List (Event κ)) (v : Visit κ) (p : Position) (e : Event κ) :
    LatestEffective (h ++ [e]) v p ↔ e = .transfer v p .effective ∨
      (LatestEffective h v p ∧ ¬ EffectiveOf v e) := by
  unfold LatestEffective
  rw [split_at_concat]
  simp only [forall_concat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, a, eq, all, t⟩ | e)
    · exact .inr ⟨⟨b, a, eq, all⟩, t⟩
    · exact .inl e
  · rintro (e | ⟨⟨b, a, eq, all⟩, t⟩)
    · exact .inr e
    · exact .inl ⟨b, a, eq, all, t⟩

theorem latestEffective_unique {h : List (Event κ)} {v : Visit κ} {p q : Position}
    (one : LatestEffective h v p) (two : LatestEffective h v q) : p = q := by
  obtain ⟨b, a, eq, all⟩ := one
  obtain ⟨b', a', eq', all'⟩ := two
  rw [eq'] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · cases c with
    | nil =>
      obtain ⟨e, -⟩ := List.cons.inj rest
      cases e
      rfl
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd (show EffectiveOf v (Event.transfer v p .effective) from rfl)
        (all' _ (by simp))
  · cases c with
    | nil =>
      obtain ⟨e, -⟩ := List.cons.inj rest
      cases e
      rfl
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd (show EffectiveOf v (Event.transfer v q .effective) from rfl)
        (all _ (by simp))

theorem latestEffective_mem {h : List (Event κ)} {v : Visit κ} {p : Position}
    (l : LatestEffective h v p) : ∃ e ∈ h, EffectiveOf v e := by
  obtain ⟨b, a, rfl, -⟩ := l
  exact ⟨.transfer v p .effective, by simp, rfl⟩

theorem effectiveOf_iff {v : Visit κ} {e : Event κ} :
    EffectiveOf v e ↔ ∃ p, e = .transfer v p .effective := by
  cases e with
  | transfer w p d => cases d <;> simp [EffectiveOf, eq_comm]
  | _ => simp [EffectiveOf]

/-- Some effective transfer has a latest one. -/
theorem exists_latestEffective {h : List (Event κ)} {v : Visit κ}
    (some : ∃ e ∈ h, EffectiveOf v e) : ∃ p, LatestEffective h v p := by
  induction h using concat_induction with
  | nil => simp at some
  | concat h e ih =>
    by_cases ef : EffectiveOf v e
    · obtain ⟨p, rfl⟩ := effectiveOf_iff.mp ef
      exact ⟨p, (latestEffective_concat _ _ _ _).mpr (.inl rfl)⟩
    · obtain ⟨x, mem, ex⟩ := some
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨p, l⟩ := ih ⟨x, mem, ex⟩
        exact ⟨p, (latestEffective_concat _ _ _ _).mpr (.inr ⟨l, ef⟩)⟩
      · rw [List.mem_singleton] at mem
        subst mem
        exact absurd ex ef

theorem controls_iff_latest {h : List (Event κ)} {v : Visit κ} {p : Position} :
    Controls h v p ↔ ¬ Uncertain h v ∧
      (LatestEffective h v p ∨ ((∀ e ∈ h, ¬ EffectiveOf v e) ∧ p = v.movement.issuer)) :=
  Iff.rfl

theorem responsible_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Responsible (h ++ [e]) v ↔ (∃ p, e = .responsible v p ∧ ServiceOn h ∧ Controls h v p) ∨
      (Responsible h v ∧ ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ TransferOf v e) := by
  unfold Responsible
  rw [split_of_concat (f := fun p => Event.responsible v p)
    (P := fun b p a => ServiceOn b ∧ Controls b v p ∧
      ∀ y ∈ a, ¬ Transition y ∧ ¬ IsCondition y ∧ ¬ TransferOf v y)]
  simp only [forall_concat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro (⟨b, p, a, eq, on, c, all, t⟩ | ⟨p, eq, on, c⟩)
    · exact .inr ⟨⟨b, p, a, eq, on, c, all⟩, t⟩
    · exact .inl ⟨p, eq, on, c⟩
  · rintro (⟨p, eq, on, c⟩ | ⟨⟨b, p, a, eq, on, c, all⟩, t⟩)
    · exact .inr ⟨p, eq, on, c⟩
    · exact .inl ⟨b, p, a, eq, on, c, all, t⟩

theorem responsible_on {h : List (Event κ)} {v : Visit κ} (r : Responsible h v) :
    ServiceOn h := by
  obtain ⟨b, p, a, rfl, on, -, all⟩ := r
  rw [show b ++ Event.responsible v p :: a = (b ++ [.responsible v p]) ++ a by simp,
    serviceOn_append _ _ fun e m => (all e m).1, serviceOn_concat]
  exact .inr ⟨on, id⟩

theorem responsible_certain {h : List (Event κ)} {v : Visit κ} (r : Responsible h v) :
    ¬ Uncertain h v := by
  obtain ⟨b, p, a, rfl, -, ⟨nu, -⟩, all⟩ := r
  rintro ⟨b', q, a', eq, all'⟩
  rcases List.append_eq_append_iff.mp eq with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · cases c with
    | nil => cases (List.cons.inj rest).1
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact (all (.transfer v q .uncertain) (by simp)).2.2 rfl
  · cases c with
    | nil => cases (List.cons.inj rest).1
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact nu ⟨b', q, c, rfl, fun y m => all' y (by simp [m])⟩

/-! Contradictions. -/

/-- Some contradiction about the movement. -/
def Contested (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b x a, h = b ++ x :: a ∧ Contradicts b v x

/-- `x` is the latest contradiction about the movement, with `b` before it and `a` after. -/
def LatestContra (h : List (Event κ)) (v : Visit κ) (b : List (Event κ)) (x : Event κ)
    (a : List (Event κ)) : Prop :=
  h = b ++ x :: a ∧ Contradicts b v x ∧
    ∀ a₁ y a₂, a = a₁ ++ y :: a₂ → ¬ Contradicts (b ++ x :: a₁) v y

/-- A resolution after the latest contradiction. -/
def Judged (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b x a, LatestContra h v b x a ∧ Event.resolved v ∈ a

/-- Position evidence after a resolution after the latest contradiction. -/
def FreshLocated (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b x a, LatestContra h v b x a ∧ ∃ a₁ a₂, a = a₁ ++ .resolved v :: a₂ ∧ Event.located v ∈ a₂

/-- A responsibility of the controlling position after a resolution after the latest
contradiction. -/
def FreshResponsible (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b x a, LatestContra h v b x a ∧ ∃ a₁ a₂, a = a₁ ++ .resolved v :: a₂ ∧
    ∃ c p d, a₂ = c ++ .responsible v p :: d ∧ Controls (b ++ x :: a₁ ++ .resolved v :: c) v p

theorem contested_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Contested (h ++ [e]) v ↔ Contested h v ∨ Contradicts h v e := by
  unfold Contested
  rw [split_concat]

theorem latestContra_concat {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    {b : List (Event κ)} {x : Event κ} {a : List (Event κ)} :
    LatestContra (h ++ [e]) v b x a ↔ (Contradicts h v e ∧ b = h ∧ x = e ∧ a = []) ∨
      (¬ Contradicts h v e ∧ ∃ a', a = a' ++ [e] ∧ LatestContra h v b x a') := by
  unfold LatestContra
  constructor
  · rintro ⟨eq, c, none⟩
    obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat a
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl ⟨c, rfl, rfl, rfl⟩
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      refine .inr ⟨?_, a', rfl, rfl, c, fun a₁ y a₂ eq' => none a₁ y (a₂ ++ [e]) (by simp [eq'])⟩
      have := none a' e [] rfl
      simpa using this
  · rintro (⟨c, rfl, rfl, rfl⟩ | ⟨n, a', rfl, rfl, c, none⟩)
    · refine ⟨rfl, c, fun a₁ y a₂ eq => ?_⟩
      exact absurd eq (by simp)
    · refine ⟨by simp, c, fun a₁ y a₂ eq => ?_⟩
      obtain rfl | ⟨a₂', z, rfl⟩ : a₂ = [] ∨ ∃ a₂' z, a₂ = a₂' ++ [z] := by
        simpa [List.concat_eq_append] using List.eq_nil_or_concat a₂
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
        simpa using n
      · rw [← List.cons_append, ← List.append_assoc] at eq
        obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
        exact none a₁ y a₂' rfl

theorem exists_latestContra {h : List (Event κ)} {v : Visit κ} (c : Contested h v) :
    ∃ b x a, LatestContra h v b x a := by
  induction h using concat_induction with
  | nil =>
    obtain ⟨b, x, a, eq, -⟩ := c
    simp at eq
  | concat h e ih =>
    by_cases ce : Contradicts h v e
    · exact ⟨h, e, [], latestContra_concat.mpr (.inl ⟨ce, rfl, rfl, rfl⟩)⟩
    · have c' : Contested h v := ((contested_concat h v e).mp c).resolve_right ce
      obtain ⟨b, x, a, l⟩ := ih c'
      exact ⟨b, x, a ++ [e], latestContra_concat.mpr (.inr ⟨ce, a, rfl, l⟩)⟩

theorem judged_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Judged (h ++ [e]) v ↔ ¬ Contradicts h v e ∧
      (Judged h v ∨ (e = .resolved v ∧ Contested h v)) := by
  unfold Judged
  constructor
  · rintro ⟨b, x, a, l, m⟩
    rcases latestContra_concat.mp l with ⟨c, rfl, rfl, rfl⟩ | ⟨n, a', rfl, l'⟩
    · simp at m
    · refine ⟨n, ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact .inl ⟨b, x, a', l', m⟩
      · rw [List.mem_singleton] at m
        exact .inr ⟨m.symm, b, x, a', l'.1, l'.2.1⟩
  · rintro ⟨n, ⟨b, x, a, l, m⟩ | ⟨rfl, c⟩⟩
    · exact ⟨b, x, a ++ [e], latestContra_concat.mpr (.inr ⟨n, a, rfl, l⟩), by simp [m]⟩
    · obtain ⟨b, x, a, l⟩ := exists_latestContra c
      exact ⟨b, x, a ++ [.resolved v], latestContra_concat.mpr (.inr ⟨n, a, rfl, l⟩), by simp⟩

theorem freshLocated_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    FreshLocated (h ++ [e]) v ↔ ¬ Contradicts h v e ∧
      (FreshLocated h v ∨ (e = .located v ∧ Judged h v)) := by
  unfold FreshLocated Judged
  constructor
  · rintro ⟨b, x, a, l, a₁, a₂, eq, m⟩
    rcases latestContra_concat.mp l with ⟨c, rfl, rfl, rfl⟩ | ⟨n, a', rfl, l'⟩
    · simp at eq
    · refine ⟨n, ?_⟩
      obtain rfl | ⟨a₂', z, rfl⟩ : a₂ = [] ∨ ∃ a₂' z, a₂ = a₂' ++ [z] := by
        simpa [List.concat_eq_append] using List.eq_nil_or_concat a₂
      · simp at m
      · rw [← List.cons_append, ← List.append_assoc] at eq
        obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
        rcases List.mem_append.mp m with m | m
        · exact .inl ⟨b, x, _, l', a₁, a₂', rfl, m⟩
        · rw [List.mem_singleton] at m
          exact .inr ⟨m.symm, b, x, _, l', by simp⟩
  · rintro ⟨n, ⟨b, x, a, l, a₁, a₂, rfl, m⟩ | ⟨rfl, b, x, a, l, m⟩⟩
    · exact ⟨b, x, _, latestContra_concat.mpr (.inr ⟨n, _, rfl, l⟩), a₁, a₂ ++ [e],
        by simp, by simp [m]⟩
    · obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem m
      exact ⟨b, x, _, latestContra_concat.mpr (.inr ⟨n, _, rfl, l⟩), a₁, a₂ ++ [.located v],
        by simp, by simp⟩

theorem freshResponsible_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    FreshResponsible (h ++ [e]) v ↔ ¬ Contradicts h v e ∧
      (FreshResponsible h v ∨ ((∃ p, e = .responsible v p ∧ Controls h v p) ∧ Judged h v)) := by
  unfold FreshResponsible Judged
  constructor
  · rintro ⟨b, x, a, l, a₁, a₂, eq, c, p, d, eq₂, ctl⟩
    rcases latestContra_concat.mp l with ⟨cn, rfl, rfl, rfl⟩ | ⟨n, a', rfl, l'⟩
    · simp at eq
    · refine ⟨n, ?_⟩
      obtain rfl | ⟨d', z, rfl⟩ : d = [] ∨ ∃ d' z, d = d' ++ [z] := by
        simpa [List.concat_eq_append] using List.eq_nil_or_concat d
      · -- the responsibility is the new event
        subst eq₂
        rw [show a₁ ++ Event.resolved v :: (c ++ [Event.responsible v p]) =
            (a₁ ++ Event.resolved v :: c) ++ [Event.responsible v p] by simp] at eq
        obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
        refine .inr ⟨⟨p, rfl, ?_⟩, b, x, _, l', by simp⟩
        have whole : b ++ x :: (a₁ ++ .resolved v :: c) = b ++ x :: a₁ ++ .resolved v :: c := by
          simp
        rw [l'.1, whole]
        exact ctl
      · subst eq₂
        rw [show a₁ ++ Event.resolved v :: (c ++ Event.responsible v p :: (d' ++ [z])) =
            (a₁ ++ Event.resolved v :: (c ++ Event.responsible v p :: d')) ++ [z] by simp] at eq
        obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
        exact .inl ⟨b, x, _, l', a₁, _, rfl, c, p, d', rfl, ctl⟩
  · rintro ⟨n, ⟨b, x, a, l, a₁, a₂, rfl, c, p, d, rfl, ctl⟩ | ⟨⟨p, rfl, ctl⟩, b, x, a, l, m⟩⟩
    · exact ⟨b, x, _, latestContra_concat.mpr (.inr ⟨n, _, rfl, l⟩), a₁,
        c ++ .responsible v p :: (d ++ [e]), by simp, c, p, d ++ [e], rfl, ctl⟩
    · obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem m
      refine ⟨b, x, _, latestContra_concat.mpr (.inr ⟨n, _, rfl, l⟩), a₁, a₂ ++ [.responsible v p],
        by simp, a₂, p, [], rfl, ?_⟩
      have whole : b ++ x :: (a₁ ++ .resolved v :: a₂) = b ++ x :: a₁ ++ .resolved v :: a₂ := by
        simp
      rw [← whole, ← l.1]
      exact ctl

/-- A later contradiction's resolution resolves every earlier one. -/
theorem resolvedIn_shift {pre a₀ a : List (Event κ)} {y : Event κ} {v : Visit κ}
    (r : ResolvedIn (pre ++ a₀ ++ [y]) a v) : ResolvedIn pre (a₀ ++ y :: a) v := by
  obtain ⟨a₁, a₂, rfl, s⟩ := r
  refine ⟨a₀ ++ y :: a₁, a₂, by simp, ?_⟩
  have : pre ++ (a₀ ++ y :: a₁) ++ [Event.resolved v] =
      pre ++ a₀ ++ [y] ++ a₁ ++ [Event.resolved v] := by simp
  rw [this]
  exact s

/-- A resolution of the latest contradiction combines its two kinds of fresh evidence. -/
theorem resolvedIn_of_fresh {h b : List (Event κ)} {x : Event κ} {a : List (Event κ)}
    {v : Visit κ} (_l : LatestContra h v b x a)
    (fl : ∃ a₁ a₂, a = a₁ ++ .resolved v :: a₂ ∧ Event.located v ∈ a₂)
    (fr : ∃ a₁ a₂, a = a₁ ++ .resolved v :: a₂ ∧
      ∃ c p d, a₂ = c ++ .responsible v p :: d ∧ Controls (b ++ x :: a₁ ++ .resolved v :: c) v p) :
    ResolvedIn (b ++ [x]) a v := by
  obtain ⟨a₁, a₂, eq₁, m⟩ := fl
  obtain ⟨a₃, a₄, eq₂, c, p, d, eq₃, ctl⟩ := fr
  subst eq₁
  rcases List.append_eq_append_iff.mp eq₂ with ⟨k, hk, rest⟩ | ⟨k, hk, rest⟩
  · subst hk
    cases k with
    | nil =>
      have e2 : a₂ = a₄ := (List.cons.inj rest).2
      subst e2
      exact ⟨a₁, a₂, rfl, m, c, p, d, eq₃, by simpa using ctl⟩
    | cons z k =>
      have hz : z = .resolved v := (List.cons.inj rest).1.symm
      have e2 : a₂ = k ++ .resolved v :: a₄ := (List.cons.inj rest).2
      subst hz
      refine ⟨a₁, a₂, rfl, m, k ++ .resolved v :: c, p, d, by rw [e2, eq₃]; simp, ?_⟩
      simpa using ctl
  · subst hk
    cases k with
    | nil =>
      have e2 : a₄ = a₂ := (List.cons.inj rest).2
      subst e2
      exact ⟨a₃, a₄, by simp, m, c, p, d, eq₃, by simpa using ctl⟩
    | cons z k =>
      have e2 : a₄ = k ++ .resolved v :: a₂ := (List.cons.inj rest).2
      refine ⟨a₃, a₄, by simp [eq₂], by rw [e2]; simp [m], c, p, d, eq₃, ?_⟩
      simpa using ctl

/-- A movement is conflicted exactly when some contradiction exists and the latest lacks a
resolution with both kinds of fresh evidence. -/
theorem conflicted_iff_fresh {h : List (Event κ)} {v : Visit κ} :
    Conflicted h v ↔ Contested h v ∧ ¬ (FreshLocated h v ∧ FreshResponsible h v) := by
  constructor
  · rintro ⟨b, x, a, eq, c, nr⟩
    refine ⟨⟨b, x, a, eq, c⟩, ?_⟩
    rintro ⟨⟨b₁, x₁, a₁, l₁, fl⟩, ⟨b₂, x₂, a₂, l₂, fr⟩⟩
    -- the two witnesses name the same latest contradiction
    have same : b₁ = b₂ ∧ x₁ = x₂ ∧ a₁ = a₂ := by
      obtain ⟨eq₁, c₁, n₁⟩ := l₁
      obtain ⟨eq₂, c₂, n₂⟩ := l₂
      rw [eq₂] at eq₁
      rcases List.append_eq_append_iff.mp eq₁ with ⟨k, rfl, rest⟩ | ⟨k, rfl, rest⟩
      · cases k with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj rest
          simp
        | cons z k =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj rest
          exact absurd c₁ (n₂ k x₁ a₁ rfl)
      · cases k with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj rest
          simp
        | cons z k =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj rest
          exact absurd c₂ (n₁ k x₂ a₂ (by simp))
    obtain ⟨rfl, rfl, rfl⟩ := same
    have res := resolvedIn_of_fresh l₁ fl fr
    -- the witness `x` is at or before the latest contradiction
    obtain ⟨eq₁, c₁, n₁⟩ := l₁
    rw [eq₁] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨k, rfl, rest⟩ | ⟨k, rfl, rest⟩
    · cases k with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj rest
        exact nr (by simpa using res)
      | cons z k =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj rest
        exact absurd c (n₁ k x a rfl)
    · cases k with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj rest
        exact nr (by simpa using res)
      | cons z k =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj rest
        exact nr (resolvedIn_shift (pre := b ++ [x]) (a₀ := k) (y := x₁) (by simpa using res))
  · rintro ⟨c, nf⟩
    obtain ⟨b, x, a, l⟩ := exists_latestContra c
    refine ⟨b, x, a, l.1, l.2.1, fun ⟨a₁, a₂, eq, m, c', p, d, eq₂, ctl⟩ => nf ⟨?_, ?_⟩⟩
    · exact ⟨b, x, a, l, a₁, a₂, eq, m⟩
    · refine ⟨b, x, a, l, a₁, a₂, eq, c', p, d, eq₂, ?_⟩
      simpa using ctl

/-! Sightings. -/

theorem seen_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    Seen (h ++ [e]) v ↔ Seen h v ∨ Names v e := by
  unfold Seen
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨x, m | rfl, n⟩
    · exact .inl ⟨x, m, n⟩
    · exact .inr n
  · rintro (⟨x, m, n⟩ | n)
    · exact ⟨x, .inl m, n⟩
    · exact ⟨e, .inr rfl, n⟩

/-! Recovery. -/

/-- The events after a reconciliation with no later reconciliation. -/
def LatestRec (h : List (Event κ)) (b : List (Event κ)) (m : List (Visit κ))
    (a : List (Event κ)) : Prop :=
  h = b ++ .reconcile m :: a ∧ ∀ y ∈ a, ¬ IsReconcile y

theorem latestRec_concat {h : List (Event κ)} {e : Event κ} {b : List (Event κ)}
    {m : List (Visit κ)} {a : List (Event κ)} :
    LatestRec (h ++ [e]) b m a ↔ (e = .reconcile m ∧ b = h ∧ a = []) ∨
      (¬ IsReconcile e ∧ ∃ a', a = a' ++ [e] ∧ LatestRec h b m a') := by
  unfold LatestRec
  constructor
  · rintro ⟨eq, none⟩
    obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat a
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl ⟨rfl, rfl, rfl⟩
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      rw [forall_concat] at none
      exact .inr ⟨none.2, a', rfl, rfl, none.1⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨n, a', rfl, rfl, none⟩)
    · exact ⟨rfl, by simp⟩
    · exact ⟨by simp, forall_concat.mpr ⟨none, n⟩⟩

theorem latestRec_unique {h b b' : List (Event κ)} {m m' : List (Visit κ)} {a a' : List (Event κ)}
    (one : LatestRec h b m a) (two : LatestRec h b' m' a') : b = b' ∧ m = m' ∧ a = a' := by
  obtain ⟨eq, none⟩ := one
  obtain ⟨eq', none'⟩ := two
  rw [eq'] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · cases c with
    | nil =>
      obtain ⟨e, rfl⟩ := List.cons.inj rest
      cases e
      simp
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd trivial (none' (.reconcile m) (by simp))
  · cases c with
    | nil =>
      obtain ⟨e, rfl⟩ := List.cons.inj rest
      cases e
      simp
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd trivial (none (.reconcile m') (by simp))

/-- A witness of `Recovered`. -/
def RecWitness (h b : List (Event κ)) (m : List (Visit κ)) (a : List (Event κ)) : Prop :=
  h = b ++ .reconcile m :: a ∧ Qualifies b m ∧
    ∀ a₁ e a₂, a = a₁ ++ e :: a₂ → ¬ Invalidates (b ++ .reconcile m :: a₁) a₁ m e

theorem forall_split_concat {α : Type} {a : List α} {e : α} {P : List α → α → Prop} :
    (∀ a₁ y a₂, a ++ [e] = a₁ ++ y :: a₂ → P a₁ y) ↔
      (∀ a₁ y a₂, a = a₁ ++ y :: a₂ → P a₁ y) ∧ P a e := by
  have := split_concat (l := a) (e := e) (P := fun a₁ y _ => ¬ P a₁ y)
  constructor
  · intro all
    refine ⟨fun a₁ y a₂ eq => Classical.byContradiction fun n =>
      ?_, Classical.byContradiction fun n => ?_⟩
    · obtain ⟨b, x, c, eq', np⟩ := this.mpr (.inl ⟨a₁, y, a₂, eq, n⟩)
      exact np (all b x c eq')
    · obtain ⟨b, x, c, eq', np⟩ := this.mpr (.inr n)
      exact np (all b x c eq')
  · rintro ⟨all, pe⟩ a₁ y a₂ eq
    exact Classical.byContradiction fun n => by
      rcases this.mp ⟨a₁, y, a₂, eq, n⟩ with ⟨b, x, c, eq', np⟩ | np
      · exact np (all b x c eq')
      · exact np pe

theorem invalidates_reconcile (pre since : List (Event κ)) (m : List (Visit κ))
    (e : Event κ) (r : IsReconcile e) : Invalidates pre since m e := by
  cases e <;> simp_all [IsReconcile, Invalidates]

theorem recWitness_latest {h b : List (Event κ)} {m : List (Visit κ)} {a : List (Event κ)}
    (w : RecWitness h b m a) : LatestRec h b m a := by
  refine ⟨w.1, fun y mem r => ?_⟩
  obtain ⟨a₁, a₂, eq⟩ := List.append_of_mem mem
  exact w.2.2 a₁ y a₂ eq (invalidates_reconcile _ _ _ _ r)

theorem recovered_iff_witness {h : List (Event κ)} :
    Recovered h ↔ ∃ b m a, RecWitness h b m a := Iff.rfl

theorem recovered_concat (h : List (Event κ)) (e : Event κ) :
    Recovered (h ++ [e]) ↔ (∃ m, e = .reconcile m ∧ Qualifies h m) ∨
      (∃ b m a, RecWitness h b m a ∧ ¬ Invalidates h a m e) := by
  unfold Recovered
  rw [split_of_concat (f := fun m => Event.reconcile m)
    (P := fun b m a => Qualifies b m ∧
      ∀ a₁ y a₂, a = a₁ ++ y :: a₂ → ¬ Invalidates (b ++ .reconcile m :: a₁) a₁ m y)]
  constructor
  · rintro (⟨b, m, a, eq, q, all⟩ | ⟨m, eq, q, -⟩)
    · rw [forall_split_concat] at all
      refine .inr ⟨b, m, a, ⟨eq, q, all.1⟩, ?_⟩
      rw [eq]
      exact all.2
    · exact .inl ⟨m, eq, q⟩
  · rintro (⟨m, eq, q⟩ | ⟨b, m, a, ⟨eq, q, all⟩, n⟩)
    · exact .inr ⟨m, eq, q, fun a₁ y a₂ eq' => absurd eq' (by simp)⟩
    · refine .inl ⟨b, m, a, eq, q, forall_split_concat.mpr ⟨all, ?_⟩⟩
      rw [← eq]
      exact n

theorem recovered_on {h : List (Event κ)} (r : Recovered h) : ServiceOn h := by
  obtain ⟨b, m, a, eq, q, all⟩ := r
  have free : ∀ e ∈ a, ¬ Transition e := fun e mem t => by
    obtain ⟨a₁, a₂, eq'⟩ := List.append_of_mem mem
    have := all a₁ e a₂ eq'
    cases e <;> simp_all [Transition, Invalidates]
  rw [eq, show b ++ Event.reconcile m :: a = (b ++ [.reconcile m]) ++ a by simp,
    serviceOn_append _ _ free, serviceOn_concat]
  exact .inr ⟨q.1, id⟩

/-- The movement is known to the latest reconciliation. -/
def KnownLatest (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b m a, LatestRec h b m a ∧ Known m a v

theorem knownLatest_concat {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    (some : ∃ b m a, LatestRec h b m a) (n : ¬ IsReconcile e) :
    KnownLatest (h ++ [e]) v ↔ KnownLatest h v ∨ e = .move ⟨v, .issued⟩ := by
  unfold KnownLatest Known
  constructor
  · rintro ⟨b, m, a, l, k⟩
    rcases latestRec_concat.mp l with ⟨rfl, -⟩ | ⟨-, a', rfl, l'⟩
    · exact absurd trivial n
    · rcases k with k | k
      · exact .inl ⟨b, m, a', l', .inl k⟩
      · rcases List.mem_append.mp k with k | k
        · exact .inl ⟨b, m, a', l', .inr k⟩
        · exact .inr (List.mem_singleton.mp k).symm
  · rintro (⟨b, m, a, l, k⟩ | rfl)
    · refine ⟨b, m, a ++ [e], latestRec_concat.mpr (.inr ⟨n, a, rfl, l⟩), ?_⟩
      rcases k with k | k
      · exact .inl k
      · exact .inr (by simp [k])
    · obtain ⟨b, m, a, l⟩ := some
      exact ⟨b, m, a ++ [_], latestRec_concat.mpr (.inr ⟨n, a, rfl, l⟩), .inr (by simp)⟩

/-! The ledger. -/

theorem activeGrant_concat (h : List (Event κ)) (v : Visit κ) (e : Event κ) :
    ActiveGrant (h ++ [e]) v ↔ e = .grant v ∨ (ActiveGrant h v ∧ e ≠ .release v) := by
  unfold ActiveGrant
  rw [split_at_concat]
  simp only [List.mem_append, List.mem_singleton, not_or, List.not_mem_nil, not_false_eq_true,
    and_true]
  constructor
  · rintro (⟨b, a, eq, n, ne⟩ | e)
    · exact .inr ⟨⟨b, a, eq, n⟩, fun x => ne x.symm⟩
    · exact .inl e
  · rintro (e | ⟨⟨b, a, eq, n⟩, ne⟩)
    · exact .inr e
    · exact .inl ⟨b, a, eq, n, fun x => ne x.symm⟩

/-! Duties.  `Cur` describes the suffix of `rest` after its latest transition while service
operates, where progress toward a release accumulates; `Within` describes any stretch of `rest`
during service, where a release may lie. -/

theorem moves_concat (h : List (Event κ)) (e : Event κ) :
    moves (h ++ [e]) = moves h ++ moves [e] := by
  simp [moves, List.filterMap_append]

def Cur (start rest : List (Event κ)) (P : List (Issued.Event κ) → Prop) : Prop :=
  ∃ r₁ seg, rest = r₁ ++ seg ∧ (∀ e ∈ seg, ¬ Transition e) ∧ ServiceOn (start ++ r₁) ∧
    P (moves seg)

def Within (start rest : List (Event κ)) (P : List (Issued.Event κ) → Prop) : Prop :=
  ∃ seg, Stretch start rest seg ∧ P (moves seg)

theorem cur_congr {start rest : List (Event κ)} {P Q : List (Issued.Event κ) → Prop}
    (same : ∀ l, P l ↔ Q l) : Cur start rest P ↔ Cur start rest Q := by
  unfold Cur
  simp only [same]

theorem cur_on {start rest : List (Event κ)} {P : List (Issued.Event κ) → Prop}
    (c : Cur start rest P) : ServiceOn (start ++ rest) := by
  obtain ⟨r₁, seg, rfl, free, on, _⟩ := c
  rw [← List.append_assoc, serviceOn_append _ _ free]
  exact on

theorem cur_or {start rest : List (Event κ)} {P Q : List (Issued.Event κ) → Prop} :
    Cur start rest (fun l => P l ∨ Q l) ↔ Cur start rest P ∨ Cur start rest Q := by
  unfold Cur
  constructor
  · rintro ⟨r₁, seg, eq, free, on, p | q⟩
    · exact .inl ⟨r₁, seg, eq, free, on, p⟩
    · exact .inr ⟨r₁, seg, eq, free, on, q⟩
  · rintro (⟨r₁, seg, eq, free, on, p⟩ | ⟨r₁, seg, eq, free, on, q⟩)
    · exact ⟨r₁, seg, eq, free, on, .inl p⟩
    · exact ⟨r₁, seg, eq, free, on, .inr q⟩

theorem cur_and {start rest : List (Event κ)} {P : List (Issued.Event κ) → Prop} {q : Prop} :
    Cur start rest (fun l => P l ∧ q) ↔ Cur start rest P ∧ q := by
  unfold Cur
  constructor
  · rintro ⟨r₁, seg, eq, free, on, p, q⟩
    exact ⟨⟨r₁, seg, eq, free, on, p⟩, q⟩
  · rintro ⟨⟨r₁, seg, eq, free, on, p⟩, q⟩
    exact ⟨r₁, seg, eq, free, on, p, q⟩

theorem cur_within {start rest : List (Event κ)} {P : List (Issued.Event κ) → Prop}
    (c : Cur start rest P) : Within start rest P := by
  obtain ⟨r₁, seg, rfl, free, on, p⟩ := c
  exact ⟨seg, ⟨r₁, [], by simp, free, on⟩, p⟩

theorem cur_nil {start : List (Event κ)} {P : List (Issued.Event κ) → Prop} (np : ¬ P []) :
    ¬ Cur start [] P := by
  rintro ⟨r₁, seg, eq, -, -, p⟩
  obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp eq.symm
  exact np p

theorem within_nil {start : List (Event κ)} {P : List (Issued.Event κ) → Prop} (np : ¬ P []) :
    ¬ Within start [] P := by
  rintro ⟨seg, ⟨r₁, r₂, eq, -, -⟩, p⟩
  have : seg = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp eq.symm).1).2
  subst this
  exact np p

theorem cur_concat {start rest : List (Event κ)} {e : Event κ} {P : List (Issued.Event κ) → Prop}
    (np : ¬ P []) :
    Cur start (rest ++ [e]) P ↔ ¬ Transition e ∧ Cur start rest fun l => P (l ++ moves [e]) := by
  constructor
  · rintro ⟨r₁, seg, eq, free, on, p⟩
    obtain rfl | ⟨seg', y, rfl⟩ : seg = [] ∨ ∃ seg' y, seg = seg' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat seg
    · exact absurd p np
    · rw [← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      rw [forall_concat] at free
      refine ⟨free.2, r₁, seg', rfl, free.1, on, ?_⟩
      show P (moves seg' ++ moves [_])
      rwa [← moves_concat]
  · rintro ⟨t, r₁, seg, rfl, free, on, p⟩
    refine ⟨r₁, seg ++ [e], by simp, forall_concat.mpr ⟨free, t⟩, on, ?_⟩
    rwa [moves_concat]

theorem within_concat {start rest : List (Event κ)} {e : Event κ}
    {P : List (Issued.Event κ) → Prop} (np : ¬ P []) :
    Within start (rest ++ [e]) P ↔
      Within start rest P ∨ (¬ Transition e ∧ Cur start rest fun l => P (l ++ moves [e])) := by
  rw [← cur_concat np]
  constructor
  · rintro ⟨seg, ⟨r₁, r₂, eq, free, on⟩, p⟩
    obtain rfl | ⟨r₂', y, rfl⟩ : r₂ = [] ∨ ∃ r₂' y, r₂ = r₂' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat r₂
    · exact .inr ⟨r₁, seg, by simpa using eq, free, on, p⟩
    · rw [← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl ⟨seg, ⟨r₁, r₂', rfl, free, on⟩, p⟩
  · rintro (⟨seg, ⟨r₁, r₂, rfl, free, on⟩, p⟩ | ⟨r₁, seg, eq, free, on, p⟩)
    · exact ⟨seg, ⟨r₁, r₂ ++ [e], by simp, free, on⟩, p⟩
    · exact ⟨seg, ⟨r₁, [], by simpa using eq, free, on⟩, p⟩

/-- `x` is the latest issue or entry of the movement, with `b` before it and `rest` after. -/
def Latest (h : List (Event κ)) (v : Visit κ) (b : List (Event κ)) (x : Event κ)
    (rest : List (Event κ)) : Prop :=
  h = b ++ x :: rest ∧ Opens v x ∧ ∀ y ∈ rest, ¬ Opens v y

theorem latest_concat {h : List (Event κ)} {v : Visit κ} {e : Event κ} {b : List (Event κ)}
    {x : Event κ} {rest : List (Event κ)} :
    Latest (h ++ [e]) v b x rest ↔ (Opens v e ∧ b = h ∧ x = e ∧ rest = []) ∨
      (¬ Opens v e ∧ ∃ rest', rest = rest' ++ [e] ∧ Latest h v b x rest') := by
  unfold Latest
  constructor
  · rintro ⟨eq, o, none⟩
    obtain rfl | ⟨r', y, rfl⟩ : rest = [] ∨ ∃ r' y, rest = r' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat rest
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl ⟨o, rfl, rfl, rfl⟩
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      rw [forall_concat] at none
      exact .inr ⟨none.2, r', rfl, rfl, o, none.1⟩
  · rintro (⟨o, rfl, rfl, rfl⟩ | ⟨n, r', rfl, rfl, o, none⟩)
    · exact ⟨rfl, o, by simp⟩
    · exact ⟨by simp, o, forall_concat.mpr ⟨none, n⟩⟩

theorem latest_unique {h : List (Event κ)} {v : Visit κ} {b b' : List (Event κ)} {x x' : Event κ}
    {r r' : List (Event κ)} (one : Latest h v b x r) (two : Latest h v b' x' r') :
    b = b' ∧ x = x' ∧ r = r' := by
  obtain ⟨eq, o, none⟩ := one
  obtain ⟨eq', o', none'⟩ := two
  rw [eq'] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · cases c with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      simp
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd o (none' x (by simp))
  · cases c with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      simp
    | cons z c =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact absurd o' (none x' (by simp))

theorem exists_latest [DecidableEq κ] {h : List (Event κ)} {v : Visit κ}
    (some : ∃ x ∈ h, Opens v x) : ∃ b x rest, Latest h v b x rest := by
  induction h using concat_induction with
  | nil => simp at some
  | concat h e ih =>
    by_cases o : Opens v e
    · exact ⟨h, e, [], latest_concat.mpr (.inl ⟨o, rfl, rfl, rfl⟩)⟩
    · obtain ⟨x, mem, ox⟩ := some
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨b, y, r, l⟩ := ih ⟨x, mem, ox⟩
        exact ⟨b, y, r ++ [e], latest_concat.mpr (.inr ⟨o, r, rfl, l⟩)⟩
      · rw [List.mem_singleton] at mem
        subst mem
        exact absurd ox o

/-- The flags' meaning after the latest issue or entry, with `start` the events up to it and
`rest` the events after it. -/
structure Progress (start rest : List (Event κ)) (v : Visit κ) (s : Issued.Flags) : Prop where
  clear : s.clear = true ↔ Cur start rest fun l => ⟨v, .clear⟩ ∈ l
  cancelled : s.cancelled = true ↔ Cur start rest fun l => ⟨v, .cancel⟩ ∈ l
  acknowledged : s.acknowledged = true ↔
    Cur start rest (List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩])
  stopped : s.stopped = true ↔
    Cur start rest (List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩])
  completed : s.completed = true ↔ Within start rest (Issued.Cleared v)
  reported : s.reported = true ↔ Within start rest (Issued.StoppedShort v)

structure DutyRep (h : List (Event κ)) (v : Visit κ) (s : Issued.Flags) : Prop where
  opened : s.opened = true ↔ ∃ x ∈ h, Opens v x
  entered : s.entered = true ↔ Event.move ⟨v, .entered⟩ ∈ h
  progress : ∀ b x rest, Latest h v b x rest → Progress (b ++ [x]) rest v s

/-- The duty's flags after one event. -/
def dutyStep [DecidableEq κ] (on : Bool) (v : Visit κ) (d : Issued.Flags) : Event κ → Issued.Flags
  | .move e =>
    if e.visit = v then
      if on || e.fact == .issued || e.fact == .entered then Issued.next d e.fact else d
    else d
  | .service _ => dropProgress d
  | _ => d

theorem slot_duty [DecidableEq κ] (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).duty = dutyStep on v s.duty e := by
  cases e <;> simp only [Slot.step, dutyStep] <;> (repeat' split) <;> rfl

theorem cur_const {start rest : List (Event κ)} {c : Prop} :
    Cur start rest (fun _ => c) ↔ ServiceOn (start ++ rest) ∧ c := by
  constructor
  · intro cur
    exact ⟨cur_on cur, by obtain ⟨_, _, _, _, _, p⟩ := cur; exact p⟩
  · rintro ⟨on, p⟩
    exact ⟨rest, [], by simp, by simp, on, p⟩

theorem mem_snoc {α : Type} {a m : α} {l : List α} : a ∈ l ++ [m] ↔ a ∈ l ∨ a = m := by
  simp

theorem progress_neutral {start rest : List (Event κ)} {v : Visit κ} {d : Issued.Flags}
    {e : Event κ} (t : ¬ Transition e)
    (other : moves [e] = [] ∨ ∃ m, moves [e] = [m] ∧ m.visit ≠ v)
    (p : Progress start rest v d) : Progress start (rest ++ [e]) v d := by
  have keep : ∀ {f : Fact} {l : List (Issued.Event κ)},
      (⟨v, f⟩ : Issued.Event κ) ∈ l ++ moves [e] ↔ ⟨v, f⟩ ∈ l := by
    intro f l
    rcases other with eq | ⟨m, eq, ne⟩
    · simp [eq]
    · rw [eq, mem_snoc]
      exact ⟨fun | .inl x => x | .inr x => absurd (congrArg Issued.Event.visit x).symm ne,
        .inl⟩
  have sub : ∀ {q : List (Issued.Event κ)} {f : Fact} {l : List (Issued.Event κ)},
      List.Sublist (q ++ [⟨v, f⟩]) (l ++ moves [e]) ↔ List.Sublist (q ++ [⟨v, f⟩]) l := by
    intro q f l
    rcases other with eq | ⟨m, eq, ne⟩
    · simp [eq]
    · rw [eq, Issued.sublist_concat_iff]
      exact ⟨fun | .inl x => x | .inr ⟨_, x⟩ => absurd (congrArg Issued.Event.visit x).symm ne,
        .inl⟩
  have cur : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
      (∀ l, P (l ++ moves [e]) ↔ P l) → (Cur start (rest ++ [e]) P ↔ Cur start rest P) := by
    intro P np same
    rw [cur_concat np, cur_congr same]
    exact ⟨fun x => x.2, fun x => ⟨t, x⟩⟩
  have within : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
      (∀ l, P (l ++ moves [e]) ↔ P l) → (Within start (rest ++ [e]) P ↔ Within start rest P) := by
    intro P np same
    rw [within_concat np, cur_congr same]
    exact ⟨fun | .inl x => x | .inr ⟨_, x⟩ => cur_within x, .inl⟩
  refine ⟨p.clear.trans (cur (P := fun l => (⟨v, .clear⟩ : Issued.Event κ) ∈ l) (by simp)
      fun l => keep).symm,
    p.cancelled.trans (cur (P := fun l => (⟨v, .cancel⟩ : Issued.Event κ) ∈ l) (by simp)
      fun l => keep).symm,
    p.acknowledged.trans (cur (P := List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩]) (by simp)
      fun l => sub (q := [⟨v, .cancel⟩])).symm,
    p.stopped.trans (cur (P := List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩])
      (by simp) fun l => sub (q := [⟨v, .cancel⟩, ⟨v, .acknowledge⟩])).symm,
    p.completed.trans (within (P := Issued.Cleared v) (by simp [Issued.Cleared])
      fun l => sub (q := [⟨v, .clear⟩])).symm,
    p.reported.trans (within (P := Issued.StoppedShort v) (by simp [Issued.StoppedShort])
      fun l => sub (q := [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩])).symm⟩

theorem progress_transition {start rest : List (Event κ)} {v : Visit κ} {d : Issued.Flags}
    {e : Event κ} (t : Transition e) (p : Progress start rest v d) :
    Progress start (rest ++ [e]) v (dropProgress d) := by
  have cur : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] → ¬ Cur start (rest ++ [e]) P := by
    intro P np c
    exact (cur_concat np).mp c |>.1 t
  have within : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
      (Within start (rest ++ [e]) P ↔ Within start rest P) := by
    intro P np
    rw [within_concat np]
    exact ⟨fun | .inl x => x | .inr ⟨n, _⟩ => absurd t n, .inl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dropProgress, Bool.false_eq_true, false_iff]
    exact cur (by simp)
  · simp only [dropProgress, Bool.false_eq_true, false_iff]
    exact cur (by simp)
  · simp only [dropProgress, Bool.false_eq_true, false_iff]
    exact cur (by simp)
  · simp only [dropProgress, Bool.false_eq_true, false_iff]
    exact cur (by simp)
  · rw [within (by simp [Issued.Cleared])]
    exact p.completed
  · rw [within (by simp [Issued.StoppedShort])]
    exact p.reported

theorem progress_move {start rest : List (Event κ)} {v : Visit κ} {d : Issued.Flags} {f : Fact}
    (nf : f ≠ .issued ∧ f ≠ .entered) {on : Bool} (hon : on = true ↔ ServiceOn (start ++ rest))
    (p : Progress start rest v d) :
    Progress start (rest ++ [.move ⟨v, f⟩]) v (if on then Issued.next d f else d) := by
  have curm : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
      (Cur start (rest ++ [.move ⟨v, f⟩]) P ↔ Cur start rest fun l => P (l ++ [⟨v, f⟩])) := by
    intro P np
    rw [cur_concat np]
    exact ⟨fun x => x.2, fun x => ⟨id, x⟩⟩
  have withinm : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
      (Within start (rest ++ [.move ⟨v, f⟩]) P ↔
        Within start rest P ∨ Cur start rest fun l => P (l ++ [⟨v, f⟩])) := by
    intro P np
    rw [within_concat np]
    exact ⟨fun | .inl x => .inl x | .inr x => .inr x.2,
      fun | .inl x => .inl x | .inr x => .inr ⟨id, x⟩⟩
  cases on with
  | false =>
    have off : ¬ ServiceOn (start ++ rest) := fun x => by simpa using hon.mpr x
    have none : ∀ {P : List (Issued.Event κ) → Prop}, ¬ Cur start rest P := fun c => off (cur_on c)
    have none' : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
        ¬ Cur start (rest ++ [.move ⟨v, f⟩]) P := fun np c => none ((curm np).mp c)
    have keep : ∀ {P : List (Issued.Event κ) → Prop}, ¬ P [] →
        (Within start (rest ++ [.move ⟨v, f⟩]) P ↔ Within start rest P) := by
      intro P np
      rw [withinm np]
      exact ⟨fun | .inl x => x | .inr x => absurd x none, .inl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨p.clear.trans ⟨fun c => absurd c none, fun c => absurd c (none' (by simp))⟩,
      p.cancelled.trans ⟨fun c => absurd c none, fun c => absurd c (none' (by simp))⟩,
      p.acknowledged.trans ⟨fun c => absurd c none, fun c => absurd c (none' (by simp))⟩,
      p.stopped.trans ⟨fun c => absurd c none, fun c => absurd c (none' (by simp))⟩,
      p.completed.trans (keep (by simp [Issued.Cleared])).symm,
      p.reported.trans (keep (by simp [Issued.StoppedShort])).symm⟩
  | true =>
    have on : ServiceOn (start ++ rest) := hon.mp rfl
    obtain ⟨pclear, pcancel, pack, pstop, pdone, preport⟩ := p
    simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [curm (by simp)]
      simp only [mem_snoc]
      rw [cur_or, cur_const, ← pclear]
      cases f <;> simp_all [Issued.next]
    · rw [curm (by simp)]
      simp only [mem_snoc]
      rw [cur_or, cur_const, ← pcancel]
      cases f <;> simp_all [Issued.next]
    · rw [curm (by simp)]
      simp only [Issued.sublist_two]
      rw [cur_or, cur_and, ← pack, ← pcancel]
      cases f <;> simp_all [Issued.next]
    · rw [curm (by simp)]
      simp only [Issued.sublist_three]
      rw [cur_or, cur_and, ← pstop, ← pack]
      cases f <;> simp_all [Issued.next]
    · rw [withinm (by simp [Issued.Cleared])]
      simp only [Issued.Cleared, Issued.sublist_two]
      rw [cur_or, cur_and]
      have absorb : (Within start rest (Issued.Cleared v) ∨
          Cur start rest (List.Sublist [⟨v, .clear⟩, ⟨v, .completionReport⟩])) ↔
          Within start rest (Issued.Cleared v) := ⟨fun | .inl x => x | .inr x => cur_within x, .inl⟩
      rw [← or_assoc, absorb, ← pdone, ← pclear]
      cases f <;> simp_all [Issued.next]
    · rw [withinm (by simp [Issued.StoppedShort])]
      simp only [Issued.StoppedShort, Issued.sublist_four]
      rw [cur_or, cur_and]
      have absorb : (Within start rest (Issued.StoppedShort v) ∨ Cur start rest
          (List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩, ⟨v, .stopReport⟩])) ↔
          Within start rest (Issued.StoppedShort v) :=
        ⟨fun | .inl x => x | .inr x => cur_within x, .inl⟩
      rw [← or_assoc, absorb, ← preport, ← pstop]
      cases f <;> simp_all [Issued.next]

theorem dutyRep_nil (v : Visit κ) : DutyRep [] v {} :=
  ⟨by simp, by simp, fun b x rest l => by simp [Latest] at l⟩

theorem progress_open {start : List (Event κ)} {v : Visit κ} {d : Issued.Flags}
    (clear : d.clear = false) (cancelled : d.cancelled = false)
    (acknowledged : d.acknowledged = false) (stopped : d.stopped = false)
    (completed : d.completed = false) (reported : d.reported = false) :
    Progress start [] v d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [clear, cancelled, acknowledged, stopped, completed, reported, Bool.false_eq_true,
      false_iff]
  · exact cur_nil (by simp)
  · exact cur_nil (by simp)
  · exact cur_nil (by simp)
  · exact cur_nil (by simp)
  · exact within_nil (by simp [Issued.Cleared])
  · exact within_nil (by simp [Issued.StoppedShort])

theorem dutyRep_step [DecidableEq κ] {h : List (Event κ)} {v : Visit κ} {d : Issued.Flags}
    (rep : DutyRep h v d) {on : Bool} (hon : on = true ↔ ServiceOn h) (e : Event κ) :
    DutyRep (h ++ [e]) v (dutyStep on v d e) := by
  by_cases o : Opens v e
  · rcases o with rfl | rfl
    · refine ⟨by simp [dutyStep, Issued.next, Opens], ?_, ?_⟩
      · have : (dutyStep on v d (.move ⟨v, .issued⟩)).entered = d.entered := by
          simp [dutyStep, Issued.next]
        rw [this, rep.entered]
        simp
      · intro b x rest l
        rcases latest_concat.mp l with ⟨_, rfl, rfl, rfl⟩ | ⟨n, _⟩
        · exact progress_open (by simp [dutyStep, Issued.next]) (by simp [dutyStep, Issued.next])
            (by simp [dutyStep, Issued.next]) (by simp [dutyStep, Issued.next])
            (by simp [dutyStep, Issued.next]) (by simp [dutyStep, Issued.next])
        · exact absurd (.inl rfl) n
    · refine ⟨by simp [dutyStep, Issued.next, Opens], by simp [dutyStep, Issued.next], ?_⟩
      intro b x rest l
      rcases latest_concat.mp l with ⟨_, rfl, rfl, rfl⟩ | ⟨n, _⟩
      · exact progress_open (by simp [dutyStep, Issued.next]) (by simp [dutyStep, Issued.next])
          (by simp [dutyStep, Issued.next]) (by simp [dutyStep, Issued.next])
          (by simp [dutyStep, Issued.next]) (by simp [dutyStep, Issued.next])
      · exact absurd (.inr rfl) n
  · have keepOpened : (dutyStep on v d e).opened = d.opened ∧
        (dutyStep on v d e).entered = d.entered := by
      cases e with
      | move m =>
        obtain ⟨w, f⟩ := m
        simp only [dutyStep]
        split
        · next same =>
          subst same
          have : f ≠ .issued ∧ f ≠ .entered :=
            ⟨fun eq => o (.inl (by rw [eq])), fun eq => o (.inr (by rw [eq]))⟩
          split <;> cases f <;> simp_all [Issued.next]
        · exact ⟨rfl, rfl⟩
      | service t => exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [keepOpened.1, rep.opened]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨x, m, ox⟩ => ⟨x, .inl m, ox⟩,
        fun ⟨x, m, ox⟩ => m.elim (fun m => ⟨x, m, ox⟩) fun eq => absurd (eq ▸ ox) o⟩
    · rw [keepOpened.2, rep.entered]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨.inl, fun | .inl m => m | .inr eq => absurd (.inr eq.symm) o⟩
    · intro b x rest l
      rcases latest_concat.mp l with ⟨oe, -⟩ | ⟨_, rest', rfl, l'⟩
      · exact absurd oe o
      have p := rep.progress b x rest' l'
      have whole : b ++ [x] ++ rest' = h := by rw [l'.1]; simp
      cases e with
      | move m =>
        obtain ⟨w, f⟩ := m
        by_cases same : w = v
        · subst same
          have nf : f ≠ .issued ∧ f ≠ .entered :=
            ⟨fun eq => o (.inl (by rw [eq])), fun eq => o (.inr (by rw [eq]))⟩
          have step : dutyStep on w d (.move ⟨w, f⟩) = if on then Issued.next d f else d := by
            cases on <;> cases f <;> simp_all [dutyStep]
          rw [step]
          exact progress_move nf (by rw [whole]; exact hon) p
        · have step : dutyStep on v d (.move ⟨w, f⟩) = d := by simp [dutyStep, same]
          rw [step]
          exact progress_neutral id (.inr ⟨⟨w, f⟩, rfl, same⟩) p
      | service t => exact progress_transition trivial p
      | condition c => exact progress_neutral id (.inl rfl) p
      | note w n => exact progress_neutral id (.inl rfl) p
      | scan => exact progress_neutral id (.inl rfl) p
      | located w => exact progress_neutral id (.inl rfl) p
      | responsible w q => exact progress_neutral id (.inl rfl) p
      | contradiction w => exact progress_neutral id (.inl rfl) p
      | transfer w q d => exact progress_neutral id (.inl rfl) p
      | resolved w => exact progress_neutral id (.inl rfl) p
      | reconcile ms => exact progress_neutral id (.inl rfl) p
      | request w => exact progress_neutral id (.inl rfl) p
      | grant w => exact progress_neutral id (.inl rfl) p
      | release w => exact progress_neutral id (.inl rfl) p

/-- The duty flags answer `Obligated`. -/
theorem unresolved_iff [DecidableEq κ] {h : List (Event κ)} {v : Visit κ} {d : Issued.Flags}
    (rep : DutyRep h v d) : d.unresolved = true ↔ Obligated h v := by
  have flags : d.unresolved = true ↔ d.opened = true ∧ ¬ d.completed = true ∧
      (d.entered = true ∨ ¬ d.reported = true) := by
    unfold Issued.Flags.unresolved
    cases d.opened <;> cases d.completed <;> cases d.entered <;> cases d.reported <;> simp
  rw [flags]
  unfold Obligated
  by_cases some : ∃ x ∈ h, Opens v x
  · obtain ⟨b, x, rest, l⟩ := exists_latest some
    have p := rep.progress b x rest l
    have unique : ∀ {P : List (Event κ) → Event κ → List (Event κ) → Prop},
        (∃ b' x' r', h = b' ++ x' :: r' ∧ Opens v x' ∧ (∀ y ∈ r', ¬ Opens v y) ∧ P b' x' r') ↔
          P b x rest := by
      intro P
      constructor
      · rintro ⟨b', x', r', eq, o, none, q⟩
        obtain ⟨rfl, rfl, rfl⟩ := latest_unique l ⟨eq, o, none⟩
        exact q
      · intro q
        exact ⟨b, x, rest, l.1, l.2.1, l.2.2, q⟩
    rw [unique]
    have issuedx : Event.move ⟨v, .entered⟩ ∉ h → x = .move ⟨v, .issued⟩ := by
      intro n
      rcases l.2.1 with eq | eq
      · exact eq
      · exact absurd (by rw [l.1, eq]; simp) n
    unfold Released
    rw [p.completed, p.reported, rep.entered, rep.opened]
    simp only [some, true_and]
    constructor
    · rintro ⟨nc, ns⟩ ⟨seg, st, c | ⟨-, n, ss⟩⟩
      · exact nc ⟨seg, st, c⟩
      · exact ns.elim (fun x => n x) fun x => x ⟨seg, st, ss⟩
    · intro nr
      refine ⟨fun ⟨seg, st, c⟩ => nr ⟨seg, st, .inl c⟩, ?_⟩
      by_cases en : Event.move ⟨v, .entered⟩ ∈ h
      · exact .inl en
      · exact .inr fun ⟨seg, st, ss⟩ => nr ⟨seg, st, .inr ⟨issuedx en, en, ss⟩⟩
  · rw [rep.opened]
    simp only [some, false_and, false_iff, not_exists, not_and]
    intro b x rest eq o
    exact absurd ⟨x, by rw [eq]; simp, o⟩ some

/-! Slots. -/

section
variable [DecidableEq κ]

/-- An event that the checker treats as a contradiction about the movement. -/
def Slot.contra (s : Slot) (v : Visit κ) (e : Event κ) : Prop :=
  e = .contradiction v ∨ ∃ p, e = .responsible v p ∧ s.controls v p = false

theorem slot_occupying (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).occupying = true ↔ e = .move ⟨v, .entered⟩ ∨
      (s.occupying = true ∧ e ≠ .move ⟨v, .clear⟩) := by
  cases e with
  | move m =>
    obtain ⟨w, f⟩ := m
    by_cases same : w = v
    · subst same
      cases f <;> simp [Slot.step]
    · simp [Slot.step, same]
  | _ => simp only [Slot.step] <;> (repeat' split) <;> simp_all

theorem slot_seen (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).seen = true ↔ s.seen = true ∨ Names v e := by
  cases e <;> simp only [Slot.step] <;> (repeat' split) <;> (try simp_all [Names])

theorem slot_located (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).located = true ↔ (e = .located v ∧ on = true) ∨
      (s.located = true ∧ ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ Observes v e ∧
        e ≠ .located v) := by
  cases e <;> simp only [Slot.step] <;> (repeat' split) <;>
    simp_all [Transition, IsCondition, Observes]

theorem slot_responsible (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).responsible = true ↔
      (∃ p, e = .responsible v p ∧ on = true ∧ s.controls v p = true) ∨
      (s.responsible = true ∧ ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ TransferOf v e) := by
  cases e <;> simp only [Slot.step] <;> (repeat' split) <;>
    simp_all [Transition, IsCondition, TransferOf, or_comm]

theorem slot_uncertain (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).uncertain = true ↔ (∃ p, e = .transfer v p .uncertain) ∨
      (s.uncertain = true ∧ ¬ TransferOf v e) := by
  cases e with
  | transfer w p d =>
    by_cases same : w = v
    · subst same
      cases d <;> simp [Slot.step, TransferOf]
    · simp [Slot.step, TransferOf, same]
  | _ => simp only [Slot.step] <;> (repeat' split) <;> simp_all [TransferOf]

theorem slot_transferred (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).transferred = true ↔ s.transferred = true ∨ EffectiveOf v e := by
  cases e with
  | transfer w p d =>
    by_cases same : w = v
    · subst same
      cases d <;> simp [Slot.step, EffectiveOf]
    · cases d <;> simp [Slot.step, EffectiveOf, same]
  | _ => simp only [Slot.step] <;> (repeat' split) <;> simp_all [EffectiveOf]

theorem slot_controller (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (∃ p, e = .transfer v p .effective ∧ (s.step on v e).controller = p) ∨
      (¬ EffectiveOf v e ∧ (s.step on v e).controller = s.controller) := by
  cases e with
  | transfer w p d =>
    by_cases same : w = v
    · subst same
      cases d <;> simp [Slot.step, EffectiveOf]
    · right
      cases d <;> simp [Slot.step, EffectiveOf, same]
  | _ => simp only [Slot.step] <;> (repeat' split) <;> simp_all [EffectiveOf]

theorem slot_contested (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).contested = true ↔ s.contested = true ∨ s.contra v e := by
  cases e <;> simp only [Slot.step, Slot.contra] <;> (repeat' split) <;> simp_all

theorem slot_judged (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).judged = true ↔ ¬ s.contra v e ∧
      (s.judged = true ∨ (e = .resolved v ∧ s.contested = true)) := by
  cases e <;> simp only [Slot.step, Slot.contra] <;> (repeat' split) <;> simp_all

theorem slot_freshLocated (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).freshLocated = true ↔ ¬ s.contra v e ∧
      (s.freshLocated = true ∨ (e = .located v ∧ s.judged = true)) := by
  cases e <;> simp only [Slot.step, Slot.contra] <;> (repeat' split) <;> simp_all

theorem slot_freshResponsible (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).freshResponsible = true ↔ ¬ s.contra v e ∧
      (s.freshResponsible = true ∨
        ((∃ p, e = .responsible v p ∧ s.controls v p = true) ∧ s.judged = true)) := by
  cases e <;> simp only [Slot.step, Slot.contra] <;> (repeat' split) <;> simp_all

theorem slot_known (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).known = match e with
      | .reconcile m => m.contains v
      | e => s.known || decide (e = .move ⟨v, .issued⟩) := by
  cases e with
  | move m =>
    obtain ⟨w, f⟩ := m
    by_cases same : w = v
    · subst same
      cases f <;> simp [Slot.step]
    · simp [Slot.step, same]
  | reconcile m => simp [Slot.step]
  | _ => simp only [Slot.step] <;> (repeat' split) <;> simp_all

theorem slot_granted (on : Bool) (v : Visit κ) (s : Slot) (e : Event κ) :
    (s.step on v e).granted = true ↔ e = .grant v ∨ (s.granted = true ∧ e ≠ .release v) := by
  cases e <;> simp only [Slot.step] <;> (repeat' split) <;> simp_all

end

/-! The slot invariant. -/

section
variable [DecidableEq κ]

structure SlotRep (h : List (Event κ)) (v : Visit κ) (s : Slot) : Prop where
  duty : DutyRep h v s.duty
  occupying : s.occupying = true ↔ Occupying h v
  seen : s.seen = true ↔ Seen h v
  located : s.located = true ↔ Located h v
  responsible : s.responsible = true ↔ Responsible h v
  uncertain : s.uncertain = true ↔ Uncertain h v
  transferred : s.transferred = true ↔ ∃ e ∈ h, EffectiveOf v e
  controller : s.transferred = true → LatestEffective h v s.controller
  contested : s.contested = true ↔ Contested h v
  judged : s.judged = true ↔ Judged h v
  freshLocated : s.freshLocated = true ↔ FreshLocated h v
  freshResponsible : s.freshResponsible = true ↔ FreshResponsible h v
  known : (∃ b m a, LatestRec h b m a) → (s.known = true ↔ KnownLatest h v)
  granted : s.granted = true ↔ ActiveGrant h v

omit [DecidableEq κ] in
theorem SlotRep.controls {h : List (Event κ)} {v : Visit κ} {s : Slot} (rep : SlotRep h v s)
    (p : Position) : s.controls v p = true ↔ Controls h v p := by
  rw [controls_iff_latest, ← rep.uncertain]
  unfold Slot.controls Slot.holder
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.not_eq_true]
  by_cases t : s.transferred = true
  · have l := rep.controller t
    obtain ⟨e₀, mem₀, ef₀⟩ := rep.transferred.mp t
    simp only [t, ↓reduceIte]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, .inl l⟩
    · rintro ⟨u, l' | ⟨none, -⟩⟩
      · exact ⟨u, latestEffective_unique l' l⟩
      · exact absurd ef₀ (none e₀ mem₀)
  · have none : ∀ e ∈ h, ¬ EffectiveOf v e := fun e mem ef =>
      t (rep.transferred.mpr ⟨e, mem, ef⟩)
    simp only [t, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, .inr ⟨none, rfl⟩⟩
    · rintro ⟨u, l | ⟨-, rfl⟩⟩
      · obtain ⟨e, mem, ef⟩ := latestEffective_mem l
        exact absurd ef (none e mem)
      · exact ⟨u, rfl⟩

theorem SlotRep.contra {h : List (Event κ)} {v : Visit κ} {s : Slot} (rep : SlotRep h v s)
    (e : Event κ) : s.contra v e ↔ Contradicts h v e := by
  unfold Slot.contra
  cases e with
  | contradiction w => simp [Contradicts]
  | responsible w p =>
    by_cases same : w = v
    · subst same
      have := rep.controls p
      simp only [Contradicts, reduceCtorEq, false_or, Event.responsible.injEq, true_and,
        exists_eq_left', true_and]
      rw [← this]
      simp
    · simp [Contradicts, same]
  | _ => simp [Contradicts]

omit [DecidableEq κ] in
theorem SlotRep.conflicted {h : List (Event κ)} {v : Visit κ} {s : Slot} (rep : SlotRep h v s) :
    s.conflicted = true ↔ Conflicted h v := by
  rw [conflicted_iff_fresh, ← rep.contested, ← rep.freshLocated, ← rep.freshResponsible]
  unfold Slot.conflicted
  cases s.contested <;> cases s.freshLocated <;> cases s.freshResponsible <;> simp

omit [DecidableEq κ] in
theorem slotRep_nil (v : Visit κ) : SlotRep [] v {} := by
  refine ⟨dutyRep_nil v, by simp [Occupying], by simp [Seen], by simp [Located],
    by simp [Responsible], by simp [Uncertain], by simp, by simp, ?_, ?_, ?_, ?_,
    fun ⟨b, m, a, eq, _⟩ => by simp at eq, by simp [ActiveGrant]⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨b, x, a, eq, -⟩
    simp at eq
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨b, x, a, ⟨eq, -⟩, -⟩
    simp at eq
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨b, x, a, ⟨eq, -⟩, -⟩
    simp at eq
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨b, x, a, ⟨eq, -⟩, -⟩
    simp at eq

omit [DecidableEq κ] in
theorem SlotRep.notConflicted {h : List (Event κ)} {v : Visit κ} {s : Slot}
    (rep : SlotRep h v s) : s.conflicted = false ↔ ¬ Conflicted h v := by
  rw [← rep.conflicted]
  simp

theorem slotRep_step {h : List (Event κ)} {v : Visit κ} {s : Slot} (rep : SlotRep h v s)
    {on : Bool} (hon : on = true ↔ ServiceOn h) (e : Event κ) :
    SlotRep (h ++ [e]) v (s.step on v e) := by
  have ctl : ∀ p, s.controls v p = true ↔ Controls h v p := rep.controls
  have con : s.contra v e ↔ Contradicts h v e := rep.contra e
  refine ⟨by rw [slot_duty]; exact dutyRep_step rep.duty hon e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [slot_occupying, occupying_concat, rep.occupying]
  · rw [slot_seen, seen_concat, rep.seen]
  · rw [slot_located, located_concat, rep.located, hon]
    constructor
    · rintro (x | ⟨l, t, c, o, -⟩)
      · exact .inl x
      · exact .inr ⟨l, t, c, o⟩
    · rintro (x | ⟨l, t, c, o⟩)
      · exact .inl x
      · by_cases el : e = .located v
        · exact .inl ⟨el, located_on l⟩
        · exact .inr ⟨l, t, c, o, el⟩
  · rw [slot_responsible, responsible_concat, rep.responsible, hon]
    simp only [ctl]
  · rw [slot_uncertain, uncertain_concat, rep.uncertain]
  · rw [slot_transferred, rep.transferred]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨x, m, ef⟩ | ef)
      · exact ⟨x, .inl m, ef⟩
      · exact ⟨e, .inr rfl, ef⟩
    · rintro ⟨x, m | rfl, ef⟩
      · exact .inl ⟨x, m, ef⟩
      · exact .inr ef
  · intro t'
    rcases slot_controller on v s e with ⟨p, rfl, eq⟩ | ⟨n, eq⟩
    · rw [eq]
      exact (latestEffective_concat _ _ _ _).mpr (.inl rfl)
    · rw [eq]
      have t : s.transferred = true := by
        rcases (slot_transferred on v s e).mp t' with t | ef
        · exact t
        · exact absurd ef n
      exact (latestEffective_concat _ _ _ _).mpr (.inr ⟨rep.controller t, n⟩)
  · rw [slot_contested, contested_concat, rep.contested, con]
  · rw [slot_judged, judged_concat, rep.judged, rep.contested, con]
  · rw [slot_freshLocated, freshLocated_concat, rep.freshLocated, rep.judged, con]
  · rw [slot_freshResponsible, freshResponsible_concat, rep.freshResponsible, rep.judged, con]
    simp only [ctl]
  · intro some'
    rw [slot_known]
    by_cases r : IsReconcile e
    · obtain ⟨m, rfl⟩ : ∃ m, e = .reconcile m := by
        cases e <;> simp_all [IsReconcile]
      have l : LatestRec (h ++ [.reconcile m]) h m [] := latestRec_concat.mpr (.inl ⟨rfl, rfl, rfl⟩)
      simp only [List.contains_iff_mem]
      constructor
      · intro mem
        exact ⟨h, m, [], l, .inl mem⟩
      · rintro ⟨b, m', a, l', k⟩
        obtain ⟨rfl, rfl, rfl⟩ := latestRec_unique l l'
        rcases k with k | k
        · exact k
        · simp at k
    · have some : ∃ b m a, LatestRec h b m a := by
        obtain ⟨b, m, a, l⟩ := some'
        rcases latestRec_concat.mp l with ⟨rfl, -⟩ | ⟨-, a', -, l'⟩
        · exact absurd trivial r
        · exact ⟨b, m, a', l'⟩
      rw [knownLatest_concat some r, ← rep.known some]
      cases e <;> simp_all [IsReconcile]
  · rw [slot_granted, activeGrant_concat, rep.granted]

end

/-! The book. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
theorem mention_of_names {v : Visit κ} {e : Event κ} (n : Names v e) : e.mention? = some v := by
  cases e <;> simp_all [Names, Event.mention?, Event.named?]

theorem mem_remember {seen : List (Visit κ)} {e : Event κ} {v : Visit κ} :
    v ∈ remember seen e ↔ v ∈ seen ∨ e.mention? = some v := by
  unfold remember
  split
  · next w eq =>
    rw [eq]
    split
    · next has =>
      constructor
      · exact .inl
      · rintro (m | eq)
        · exact m
        · cases eq
          simpa using has
    · simp only [List.mem_cons, Option.some.injEq]
      constructor
      · rintro (rfl | m)
        · exact .inr rfl
        · exact .inl m
      · rintro (m | rfl)
        · exact .inr m
        · exact .inl rfl
  · next none =>
    rw [none]
    simp

omit [DecidableEq κ] in
theorem requests_concat (h : List (Event κ)) (e : Event κ) :
    requests (h ++ [e]) = requests h + match e with
      | .request _ => 1
      | _ => 0 := by
  simp only [requests, List.filter_append, List.length_append]
  cases e <;> rfl

structure Represents (h : List (Event κ)) (b : Book κ) : Prop where
  on : b.mode = .on ↔ ServiceOn h
  lost : b.mode = .lost ↔ Lost h
  recovered : b.recovered = true ↔ Recovered h
  slots : ∀ v, SlotRep h v (b.slots v)
  seen : ∀ v, v ∈ b.seen ↔ ∃ e ∈ h, e.mention? = some v
  replies : b.replies.length = requests h

omit [DecidableEq κ] in
theorem represents_nil : Represents ([] : List (Event κ)) Book.empty :=
  ⟨by simp [Book.empty, ServiceOn], by simp [Book.empty, Lost], by simp [Book.empty, Recovered],
    slotRep_nil, by simp [Book.empty], rfl⟩

omit [DecidableEq κ] in
theorem book_on {h : List (Event κ)} {b : Book κ} (rep : Represents h b) :
    b.on = true ↔ ServiceOn h := by
  rw [← rep.on]
  unfold Book.on
  cases b.mode <;> simp

omit [DecidableEq κ] in
theorem seen_of_names {h : List (Event κ)} {b : Book κ} (rep : Represents h b) {v : Visit κ}
    (n : v ∈ named h) : v ∈ b.seen := by
  obtain ⟨e, mem, eq⟩ := List.mem_filterMap.mp n
  exact (rep.seen v).mpr ⟨e, mem, mention_of_names (names_iff.mpr eq)⟩

omit [DecidableEq κ] in
theorem seen_of_relevant {h : List (Event κ)} {b : Book κ} (rep : Represents h b) {v : Visit κ}
    (r : Relevant h v) : v ∈ b.seen := by
  rcases List.mem_append.mp (relevant_named r) with n | g
  · exact seen_of_names rep n
  · obtain ⟨e, mem, eq⟩ := List.mem_filterMap.mp g
    refine (rep.seen v).mpr ⟨e, mem, ?_⟩
    cases e <;> simp_all [Event.mention?]

theorem relevant_iff {h : List (Event κ)} {b : Book κ} (rep : Represents h b) (v : Visit κ) :
    (b.slots v).relevant = true ↔ Relevant h v := by
  unfold Slot.relevant Relevant
  rw [Bool.or_eq_true, Bool.or_eq_true, unresolved_iff (rep.slots v).duty, (rep.slots v).seen,
    (rep.slots v).granted, or_assoc]

theorem covers_iff {h : List (Event κ)} {b : Book κ} (rep : Represents h b) (m : List (Visit κ)) :
    b.covers m = true ↔ ∀ v, Relevant h v → v ∈ m := by
  unfold Book.covers
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  constructor
  · intro all v r
    rcases all v (seen_of_relevant rep r) with nr | mem
    · exact absurd ((relevant_iff rep v).mpr r) (by simp [nr])
    · exact mem
  · intro all v _
    by_cases r : Relevant h v
    · exact .inr (all v r)
    · exact .inl (by
        cases eq : (b.slots v).relevant
        · rfl
        · exact absurd ((relevant_iff rep v).mp eq) r)

theorem qualifies_book {h : List (Event κ)} {b : Book κ} (rep : Represents h b)
    (m : List (Visit κ)) : (b.on && b.covers m && b.ready m) = true ↔ Qualifies h m := by
  unfold Qualifies Ready Book.ready
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  rw [book_on rep, covers_iff rep]
  constructor
  · rintro ⟨⟨on, cov⟩, rd⟩
    refine ⟨on, cov, fun v mem => ?_⟩
    obtain ⟨⟨l, r⟩, c⟩ := rd v mem
    exact ⟨(rep.slots v).located.mp l, (rep.slots v).responsible.mp r,
      (rep.slots v).notConflicted.mp c⟩
  · rintro ⟨on, cov, acc⟩
    refine ⟨⟨on, cov⟩, fun v mem => ?_⟩
    obtain ⟨l, r, c⟩ := acc v mem
    exact ⟨⟨(rep.slots v).located.mpr l, (rep.slots v).responsible.mpr r⟩,
      (rep.slots v).notConflicted.mpr c⟩

omit [DecidableEq κ] in
/-- On a recovered history, the checker reads each event's invalidation of the latest
reconciliation. -/
theorem invalidates_book {h : List (Event κ)} {b : Book κ} (rep : Represents h b)
    {b' : List (Event κ)} {m : List (Visit κ)} {a : List (Event κ)} (w : RecWitness h b' m a)
    (e : Event κ) : b.invalidates e = true ↔ Invalidates h a m e := by
  have l := recWitness_latest w
  have known : ∀ v, (b.slots v).known = true ↔ Known m a v := by
    intro v
    rw [(rep.slots v).known ⟨b', m, a, l⟩]
    constructor
    · rintro ⟨b₁, m₁, a₁, l₁, k⟩
      obtain ⟨rfl, rfl, rfl⟩ := latestRec_unique l₁ l
      exact k
    · exact fun k => ⟨b', m, a, l, k⟩
  have knownF : ∀ v, (b.slots v).known = false ↔ ¬ Known m a v := fun v => by
    rw [← known v]
    simp
  cases e with
  | move x =>
    obtain ⟨w, f⟩ := x
    simp only [Book.invalidates, Invalidates, Bool.and_eq_true, Bool.not_eq_true', knownF,
      TowerFact]
    cases f <;> simp
  | located w => simp [Book.invalidates, Invalidates, knownF]
  | resolved w => simp [Book.invalidates, Invalidates, knownF]
  | responsible w p =>
    simp only [Book.invalidates, Invalidates, Bool.not_eq_true', Bool.and_eq_false_iff]
    rw [← (rep.slots w).controls p, ← known w]
    cases (b.slots w).controls w p <;> cases (b.slots w).known <;> simp
  | _ => simp [Book.invalidates, Invalidates]

omit [DecidableEq κ] in
theorem disputed_iff_book {h : List (Event κ)} {b : Book κ} (rep : Represents h b) :
    b.disputed = true ↔ Disputed h := by
  unfold Book.disputed Disputed
  simp only [List.any_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨v, -, c | u⟩
    · exact ⟨v, .inl ((rep.slots v).conflicted.mp c)⟩
    · exact ⟨v, .inr ((rep.slots v).uncertain.mp u)⟩
  · rintro ⟨v, c | u⟩
    · exact ⟨v, seen_of_names rep (conflicted_named c), .inl ((rep.slots v).conflicted.mpr c)⟩
    · exact ⟨v, seen_of_names rep (uncertain_named u), .inr ((rep.slots v).uncertain.mpr u)⟩

theorem represents_step {h : List (Event κ)} {b : Book κ} (rep : Represents h b) (e : Event κ) :
    Represents (h ++ [e]) (b.step e) := by
  have hon := book_on rep
  have slots : ∀ v, SlotRep (h ++ [e]) v ((b.slots v).step b.on v e) :=
    fun v => slotRep_step (rep.slots v) hon e
  have seen : ∀ v, v ∈ remember b.seen e ↔ ∃ x ∈ h ++ [e], x.mention? = some v := by
    intro v
    rw [mem_remember, rep.seen]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨x, m, eq⟩ | eq)
      · exact ⟨x, .inl m, eq⟩
      · exact ⟨e, .inr rfl, eq⟩
    · rintro ⟨x, m | rfl, eq⟩
      · exact .inl ⟨x, m, eq⟩
      · exact .inr eq
  have keepSeen : e.mention? = none → ∀ v, v ∈ b.seen ↔ ∃ x ∈ h ++ [e], x.mention? = some v := by
    intro none v
    rw [← seen v]
    simp [remember, none]
  have noRec : ∀ (n : ¬ IsReconcile e),
      (Recovered (h ++ [e]) ↔ Recovered h ∧ b.invalidates e = false) := by
    intro n
    rw [recovered_concat]
    constructor
    · rintro (⟨m, rfl, -⟩ | ⟨b', m, a, w, ni⟩)
      · exact absurd trivial n
      · exact ⟨⟨b', m, a, w⟩, by
          cases eq : b.invalidates e
          · rfl
          · exact absurd ((invalidates_book rep w e).mp eq) ni⟩
    · rintro ⟨⟨b', m, a, w⟩, ni⟩
      exact .inr ⟨b', m, a, w, fun x => by simp [(invalidates_book rep w e).mpr x] at ni⟩
  cases e with
  | service t =>
    refine ⟨?_, ?_, ?_, slots, keepSeen rfl, by simp [Book.step, requests_concat, rep.replies]⟩
    · rw [serviceOn_concat]
      cases t <;> simp [Book.step, Transition]
    · rw [lost_concat]
      cases t <;> simp [Book.step, Transition]
    · rw [noRec (by simp [IsReconcile])]
      simp [Book.step, Book.invalidates]
  | request v =>
    refine ⟨?_, ?_, ?_, slots, seen, ?_⟩
    · rw [serviceOn_concat, ← rep.on]
      simp [Book.step, Transition]
    · rw [lost_concat, ← rep.lost]
      simp [Book.step, Transition]
    · rw [noRec (by simp [IsReconcile]), ← rep.recovered]
      simp [Book.step, Book.invalidates]
    · simp [Book.step, requests_concat, rep.replies]
  | reconcile m =>
    refine ⟨?_, ?_, ?_, slots, keepSeen rfl, by simp [Book.step, requests_concat, rep.replies]⟩
    · rw [serviceOn_concat, ← rep.on]
      simp [Book.step, Transition]
    · rw [lost_concat, ← rep.lost]
      simp [Book.step, Transition]
    · rw [recovered_concat]
      simp only [Book.step]
      rw [qualifies_book rep]
      constructor
      · intro q
        exact .inl ⟨m, rfl, q⟩
      · rintro (⟨m', eq, q⟩ | ⟨b', m', a, w, ni⟩)
        · cases eq
          exact q
        · exact absurd trivial ni
  | _ =>
    refine ⟨?_, ?_, ?_, slots, seen, by simp [Book.step, requests_concat, rep.replies]⟩
    · rw [serviceOn_concat, ← rep.on]
      simp [Book.step, Transition]
    · rw [lost_concat, ← rep.lost]
      simp [Book.step, Transition]
    · rw [noRec (by simp [IsReconcile]), ← rep.recovered]
      simp [Book.step]

theorem run_concat (h : List (Event κ)) (e : Event κ) : run (h ++ [e]) = (run h).step e := by
  simp [run, List.foldl_append]

theorem run_represents (h : List (Event κ)) : Represents h (run h) := by
  induction h using concat_induction with
  | nil => exact represents_nil
  | concat h e ih =>
    rw [run_concat]
    exact represents_step ih e

end

/-! Main results. -/

section
variable [DecidableEq κ]

theorem step_slots (b : Book κ) (e : Event κ) (v : Visit κ) :
    (b.step e).slots v = (b.slots v).step b.on v e := by
  cases e <;> rfl

/-- After every history, the checker's authority status is the specification's, for every
status. -/
theorem authority_spec (h : List (Event κ)) (st : Status) :
    (run h).authority = st ↔ Holds h st := by
  have rep := run_represents h
  unfold Book.authority
  cases m : (run h).mode with
  | closed =>
    have non : ¬ ServiceOn h := fun x => by rw [← rep.on, m] at x; cases x
    have nl : ¬ Lost h := fun x => by rw [← rep.lost, m] at x; cases x
    have nr : ¬ Recovered h := fun x => non (recovered_on x)
    cases st <;> simp [Holds, non, nl, nr]
  | lost =>
    have l : Lost h := rep.lost.mp m
    have non : ¬ ServiceOn h := fun x => not_on_lost x l
    have nr : ¬ Recovered h := fun x => non (recovered_on x)
    cases st <;> simp [Holds, non, l, nr]
  | on =>
    have on := rep.on.mp m
    have nl := not_on_lost on
    by_cases r : (run h).recovered = true
    · have rr := rep.recovered.mp r
      cases st <;> simp [Holds, r, rr, on, nl]
    · have nr : ¬ Recovered h := fun x => r (rep.recovered.mpr x)
      by_cases d : (run h).disputed = true
      · have dd := (disputed_iff_book rep).mp d
        cases st <;> simp [Holds, r, d, nr, dd, on, nl]
      · have nd : ¬ Disputed h := fun x => d ((disputed_iff_book rep).mpr x)
        cases st <;> simp [Holds, r, d, nr, nd, on, nl]

/-- Exactly one status holds after every history. -/
theorem status_unique {h : List (Event κ)} {st st' : Status} (one : Holds h st)
    (two : Holds h st') : st = st' := by
  rw [← authority_spec] at one two
  rw [← one, ← two]

/-- The duty flags of every movement answer `Obligated`. -/
theorem obligation_spec (h : List (Event κ)) (v : Visit κ) :
    ((run h).slots v).duty.unresolved = true ↔ Obligated h v :=
  unresolved_iff ((run_represents h).slots v).duty

theorem occupancy_spec (h : List (Event κ)) (v : Visit κ) :
    ((run h).slots v).occupying = true ↔ Occupying h v :=
  ((run_represents h).slots v).occupying

/-- Every flag of every movement's slot answers its history predicate. -/
theorem slot_spec (h : List (Event κ)) (v : Visit κ) :
    (((run h).slots v).relevant = true ↔ Relevant h v) ∧
      (((run h).slots v).seen = true ↔ Seen h v) ∧
      (((run h).slots v).located = true ↔ Located h v) ∧
      (((run h).slots v).responsible = true ↔ Responsible h v) ∧
      (((run h).slots v).uncertain = true ↔ Uncertain h v) ∧
      (∀ p, ((run h).slots v).controls v p = true ↔ Controls h v p) ∧
      (((run h).slots v).conflicted = true ↔ Conflicted h v) ∧
      (((run h).slots v).granted = true ↔ ActiveGrant h v) := by
  have rep := run_represents h
  exact ⟨relevant_iff rep v, (rep.slots v).seen, (rep.slots v).located,
    (rep.slots v).responsible, (rep.slots v).uncertain, (rep.slots v).controls,
    (rep.slots v).conflicted, (rep.slots v).granted⟩

/-- The exclusion test passes exactly when no movement on the physical runway has an open
duty. -/
theorem free_spec (h : List (Event κ)) (r : Runway) :
    (run h).free r = true ↔ ¬ Occupied h r := by
  have rep := run_represents h
  unfold Book.free Occupied
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_exists, not_and]
  constructor
  · intro all v strip o
    rcases all v (seen_of_names rep (obligated_named o)) with n | n
    · exact n strip
    · exact absurd ((obligation_spec h v).mpr o) (by simp [n])
  · intro none v _
    by_cases strip : v.runway = r
    · exact .inr (by
        cases eq : ((run h).slots v).duty.unresolved
        · rfl
        · exact absurd ((obligation_spec h v).mp eq) (none v strip))
    · exact .inl strip

/-- The ledger's test passes exactly when the ledger holds no grant on the physical runway. -/
theorem unheld_spec (h : List (Event κ)) (r : Runway) :
    (run h).unheld r = true ↔ ¬ Held h r := by
  have rep := run_represents h
  unfold Book.unheld Held
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_exists, not_and]
  constructor
  · intro all v strip g
    have seen : v ∈ (run h).seen := by
      obtain ⟨b, a, eq, -⟩ := g
      exact (rep.seen v).mpr ⟨.grant v, by rw [eq]; simp, rfl⟩
    rcases all v seen with n | n
    · exact n strip
    · exact absurd ((rep.slots v).granted.mpr g) (by simp [n])
  · intro none v _
    by_cases strip : v.runway = r
    · exact .inr (by
        cases eq : ((run h).slots v).granted
        · rfl
        · exact absurd ((rep.slots v).granted.mp eq) (none v strip))
    · exact .inl strip

/-- A proposed grant passes exactly when the authority is recovered and both the exclusion test
and the ledger's test pass on its physical runway. -/
theorem grant_spec (h : List (Event κ)) (v : Visit κ) :
    (run h).grant v = true ↔ Grant h v := by
  unfold Book.grant Reply.granted Book.reply Grant
  simp only [Bool.and_eq_true, beq_iff_eq]
  rw [authority_spec, free_spec, unheld_spec, and_assoc]
  rfl

theorem replies_concat (h : List (Event κ)) (e : Event κ) :
    (run (h ++ [e])).replies = (run h).replies ++ match e with
      | .request v => [(run h).reply v]
      | _ => [] := by
  rw [run_concat]
  cases e <;> simp [Book.step]

/-- Later events never revise an earlier reply. -/
theorem replies_prefix (h g : List (Event κ)) :
    ∃ more, (run (h ++ g)).replies = (run h).replies ++ more := by
  induction g using concat_induction with
  | nil => exact ⟨[], by simp⟩
  | concat g e ih =>
    obtain ⟨more, eq⟩ := ih
    rw [← List.append_assoc, replies_concat, eq, List.append_assoc]
    exact ⟨_, rfl⟩

/-- The reply to each proposed grant states the specification's authority status, exclusion
test, and ledger's test on the events before it. -/
theorem reply_at {h before after : List (Event κ)} {v : Visit κ}
    (split : h = before ++ .request v :: after) :
    ∃ x, (run h).replies[requests before]? = some x ∧ Holds before x.authority ∧
      (x.free = true ↔ ¬ Occupied before v.runway) ∧ (x.unheld = true ↔ ¬ Held before v.runway) ∧
      (x.granted = true ↔ Grant before v) := by
  obtain ⟨more, eq⟩ := replies_prefix (before ++ [.request v]) after
  have whole : h = (before ++ [.request v]) ++ after := by rw [split]; simp
  refine ⟨(run before).reply v, ?_, (authority_spec before _).mp rfl, free_spec before _,
    unheld_spec before _, grant_spec before v⟩
  rw [whole, eq, replies_concat, ← (run_represents before).replies]
  simp

end

/-! Preserved obligations. -/

section
variable [DecidableEq κ]

theorem dropProgress_unresolved (d : Issued.Flags) :
    (dropProgress d).unresolved = d.unresolved :=
  rfl

/-- A service transition opens and releases no duty and leaves every occupancy as it was. -/
theorem transition_keeps (h : List (Event κ)) (t : Service) (v : Visit κ) :
    (Obligated (h ++ [.service t]) v ↔ Obligated h v) ∧
      (Occupying (h ++ [.service t]) v ↔ Occupying h v) := by
  refine ⟨?_, ?_⟩
  · rw [← obligation_spec, ← obligation_spec, run_concat]
    simp only [Book.step, slot_duty, dutyStep, dropProgress_unresolved]
  · rw [occupying_concat]
    simp

/-- A duty step that releases an open duty is a completion report or a stop report of the
movement while service operates. -/
theorem dutyStep_release {on : Bool} {v : Visit κ} {d : Issued.Flags} {e : Event κ}
    (open_ : d.unresolved = true) (released : (dutyStep on v d e).unresolved = false) :
    on = true ∧ (e = .move ⟨v, .completionReport⟩ ∨ e = .move ⟨v, .stopReport⟩) := by
  cases e with
  | move m =>
    obtain ⟨w, f⟩ := m
    simp only [dutyStep] at released
    by_cases same : w = v
    · subst same
      simp only [↓reduceIte] at released
      cases on <;> cases f <;>
        simp_all [Issued.next, Issued.Flags.unresolved]
    · simp only [same, ↓reduceIte] at released
      simp_all
  | service t =>
    simp only [dutyStep, dropProgress_unresolved] at released
    simp_all
  | _ => simp_all [dutyStep]

/-- Only a completion report or a stop report of the movement, while tower service operates,
releases its duty: no transition, CTAF report, renewed contact, witness, scan, observation,
position evidence, responsibility, reconciliation, condition change, or request does. -/
theorem released_only_by_report {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    (before : Obligated h v) (after : ¬ Obligated (h ++ [e]) v) :
    ServiceOn h ∧ (e = .move ⟨v, .completionReport⟩ ∨ e = .move ⟨v, .stopReport⟩) := by
  have rep := run_represents h
  rw [← obligation_spec] at before after
  rw [run_concat] at after
  have step : ((run h).step e).slots v = ((run h).slots v).step (run h).on v e := by
    cases e <;> rfl
  rw [step, slot_duty] at after
  obtain ⟨on, which⟩ := dutyStep_release before (by simpa using after)
  exact ⟨(book_on rep).mp on, which⟩

/-- An observed clear ends the occupancy and leaves the duty open. -/
theorem departure_keeps_duty (h : List (Event κ)) (v : Visit κ) :
    ¬ Occupying (h ++ [.move ⟨v, .clear⟩]) v ∧
      (Obligated h v → Obligated (h ++ [.move ⟨v, .clear⟩]) v) := by
  refine ⟨?_, fun o => ?_⟩
  · rw [occupying_concat]
    simp
  · refine Classical.byContradiction fun n => ?_
    obtain ⟨-, which⟩ := released_only_by_report o n
    rcases which with eq | eq <;> cases eq

theorem slot_occupying_duty {on : Bool} {v : Visit κ} {s : Slot} (e : Event κ)
    (inv : s.occupying = true → s.duty.opened = true ∧ s.duty.entered = true ∧
      s.duty.completed = false ∧ s.duty.clear = false) :
    (s.step on v e).occupying = true → (s.step on v e).duty.opened = true ∧
      (s.step on v e).duty.entered = true ∧ (s.step on v e).duty.completed = false ∧
      (s.step on v e).duty.clear = false := by
  rw [slot_occupying, slot_duty]
  cases e with
  | move m =>
    obtain ⟨w, f⟩ := m
    by_cases same : w = v
    · subst same
      cases on <;> cases f <;> simp_all [dutyStep, Issued.next]
    · simp_all [dutyStep]
  | service t => simp_all [dutyStep, dropProgress]
  | _ => simp_all [dutyStep]

/-- An occupying movement has an open duty, so the exclusion test covers known occupancy. -/
theorem occupying_obligated {h : List (Event κ)} {v : Visit κ} (o : Occupying h v) :
    Obligated h v := by
  have inv : ∀ h : List (Event κ), ((run h).slots v).occupying = true →
      ((run h).slots v).duty.opened = true ∧ ((run h).slots v).duty.entered = true ∧
      ((run h).slots v).duty.completed = false ∧ ((run h).slots v).duty.clear = false := by
    intro h
    induction h using concat_induction with
    | nil => simp [run, Book.empty]
    | concat h e ih =>
      rw [run_concat]
      have step : ((run h).step e).slots v = ((run h).slots v).step (run h).on v e := by
        cases e <;> rfl
      rw [step]
      exact slot_occupying_duty e ih
  rw [← occupancy_spec] at o
  rw [← obligation_spec]
  obtain ⟨op, en, co, -⟩ := inv h o
  simp [Issued.Flags.unresolved, op, en, co]

/-- An event that is not issued-movement evidence opens and releases no duty: a transition, a
handover of responsibility, a control-transfer decision, a contradiction, a resolution, a
report, a scan, a reconciliation, a proposed grant, or a record of the ledger. -/
theorem nonmove_keeps (h : List (Event κ)) (e : Event κ) (n : ∀ x, e ≠ .move x) (v : Visit κ) :
    Obligated (h ++ [e]) v ↔ Obligated h v := by
  rw [← obligation_spec, ← obligation_spec, run_concat, step_slots, slot_duty]
  cases e with
  | move x => exact absurd rfl (n x)
  | service t => simp [dutyStep, dropProgress_unresolved]
  | _ => simp [dutyStep]

end

/-! The issued-movement duty under continuous service. -/

section

theorem moves_append (a b : List (Event κ)) : moves (a ++ b) = moves a ++ moves b := by
  simp [moves, List.filterMap_append]

/-- A split of the issued-movement evidence comes from a split of the history at the same
event. -/
theorem moves_split {g : List (Event κ)} {B R : List (Issued.Event κ)} {x : Issued.Event κ}
    (eq : moves g = B ++ x :: R) : ∃ b r, g = b ++ .move x :: r ∧ moves b = B ∧ moves r = R := by
  induction g generalizing B with
  | nil => simp [moves] at eq
  | cons y g ih =>
    cases y with
    | move z =>
      cases B with
      | nil =>
        simp only [moves, List.filterMap_cons, List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, eq⟩ := eq
        exact ⟨[], g, rfl, rfl, eq⟩
      | cons w B =>
        simp only [moves, List.filterMap_cons, List.cons_append, List.cons.injEq] at eq
        obtain ⟨hz, eq⟩ := eq
        subst hz
        obtain ⟨b, r, hg, mb, mr⟩ := ih eq
        subst hg
        exact ⟨.move z :: b, r, rfl, by simp [moves, ← mb], mr⟩
    | _ =>
      have eq' : moves g = B ++ x :: R := by simpa [moves] using eq
      obtain ⟨b, r, hg, mb, mr⟩ := ih eq'
      subst hg
      exact ⟨_ :: b, r, rfl, by simp [moves, ← mb], mr⟩

theorem opens_move {v : Visit κ} {y : Event κ} :
    Opens v y ↔ ∃ x, y = .move x ∧ Issued.Opening v x := by
  cases y <;> simp [Opens, Issued.Opening]

theorem no_opens_iff {v : Visit κ} {r : List (Event κ)} :
    (∀ y ∈ r, ¬ Opens v y) ↔ ∀ y ∈ moves r, ¬ Issued.Opening v y := by
  simp only [moves, List.mem_filterMap]
  constructor
  · rintro all x ⟨y, mem, eq⟩ o
    cases y <;> simp at eq
    subst eq
    exact all _ mem (opens_move.mpr ⟨_, rfl, o⟩)
  · intro all y mem o
    obtain ⟨x, rfl, ox⟩ := opens_move.mp o
    exact all x ⟨_, mem, rfl⟩ ox

theorem entered_moves {v : Visit κ} {h : List (Event κ)} :
    Event.move ⟨v, .entered⟩ ∈ h ↔ (⟨v, .entered⟩ : Issued.Event κ) ∈ moves h := by
  simp only [moves, List.mem_filterMap]
  constructor
  · exact fun m => ⟨_, m, rfl⟩
  · rintro ⟨y, m, eq⟩
    cases y <;> simp at eq
    subst eq
    exact m

/-- Where both models assume continuous service, the tower's duty is the issued-movement model's
open duty: after a restoration with no later transition, a movement is obligated exactly when
`Demos.ATC.Issued.Open` holds of the issued-movement evidence. -/
theorem obligated_issued (g : List (Event κ)) (free : ∀ e ∈ g, ¬ Transition e) (v : Visit κ) :
    Obligated (.service .restored :: g) v ↔ Issued.Open (moves g) v := by
  have on : ∀ c : List (Event κ), (∀ e ∈ c, ¬ Transition e) →
      ServiceOn (.service .restored :: c) :=
    fun c all => ⟨[], c, rfl, all⟩
  have released : ∀ before x rest, Event.service .restored :: g = before ++ x :: rest →
      (Released (.service .restored :: g) before v x rest ↔
        Issued.Cleared v (moves rest) ∨ (x = .move ⟨v, .issued⟩ ∧
          Event.move ⟨v, .entered⟩ ∉ (.service .restored :: g) ∧
          Issued.StoppedShort v (moves rest))) := by
    intro before x rest eq
    have restFree : ∀ e ∈ rest, ¬ Transition e := fun e mem =>
      by
        cases before with
        | nil =>
          cases eq
          exact free e mem
        | cons z b =>
          simp only [List.cons_append, List.cons.injEq] at eq
          obtain ⟨-, rfl⟩ := eq
          exact free e (by simp [mem])
    have onAll : ∀ r₁, (∃ r₂ seg, rest = r₁ ++ seg ++ r₂) → ServiceOn (before ++ [x] ++ r₁) := by
      rintro r₁ ⟨r₂, seg, rfl⟩
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact on r₁ fun e mem => free e (by simp [mem])
      | cons z b =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        simp only [List.cons_append]
        refine on _ fun e mem => free e ?_
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with (m | m) | m
        · simp [m]
        · simp [m]
        · simp [m]
    unfold Released Stretch
    constructor
    · rintro ⟨seg, ⟨r₁, r₂, rfl, -, -⟩, c | ⟨ex, en, ss⟩⟩
      · refine .inl (c.trans ?_)
        rw [moves_append, moves_append]
        exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      · refine .inr ⟨ex, en, ss.trans ?_⟩
        rw [moves_append, moves_append]
        exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    · rintro (c | ⟨ex, en, ss⟩)
      · exact ⟨rest, ⟨[], [], by simp, restFree, by simpa using onAll [] ⟨[], rest, by simp⟩⟩,
          .inl c⟩
      · exact ⟨rest, ⟨[], [], by simp, restFree, by simpa using onAll [] ⟨[], rest, by simp⟩⟩,
          .inr ⟨ex, en, ss⟩⟩
  unfold Obligated Issued.Open
  constructor
  · rintro ⟨before, x, rest, eq, o, none, nr⟩
    obtain ⟨y, rfl, oy⟩ := opens_move.mp o
    rw [released before _ rest eq] at nr
    cases before with
    | nil => cases eq
    | cons z b =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      refine ⟨moves b, y, moves rest, by simp [moves], oy, no_opens_iff.mp none,
        fun c => nr (.inl c), fun ⟨ex, en, ss⟩ => nr (.inr ⟨by rw [ex], ?_, ss⟩)⟩
      intro mem
      simp only [List.mem_cons, List.mem_append] at mem
      rcases mem with m | m | m | m
      · cases m
      · exact en (entered_moves.mp (by simp [m]))
      · cases m
        simp at ex
      · exact en (entered_moves.mp (by simp [m]))
  · rintro ⟨B, y, R, eq, oy, none, nc, ns⟩
    obtain ⟨b, r, rfl, rfl, rfl⟩ := moves_split eq
    refine ⟨.service .restored :: b, .move y, r, by simp, opens_move.mpr ⟨y, rfl, oy⟩,
      no_opens_iff.mpr none, ?_⟩
    rw [released _ _ r (by simp)]
    rintro (c | ⟨ex, en, ss⟩)
    · exact nc c
    · cases ex
      exact ns ⟨rfl, fun m => en (by
        have := entered_moves.mpr m
        simp only [List.mem_cons, List.mem_append] at this ⊢
        exact .inr this), ss⟩

end

/-! Recovered authority requires current evidence. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- A condition change, a transition, contradictory evidence, a control-transfer decision, or a
report about any movement withdraws the recovered authority. -/
theorem withdrawn (h : List (Event κ)) (e : Event κ)
    (kind : IsCondition e ∨ Transition e ∨ (∃ v, e = .contradiction v) ∨
      (∃ v p d, e = .transfer v p d) ∨ (∃ v n, e = .note v n)) : ¬ Recovered (h ++ [e]) := by
  rw [recovered_concat]
  rintro (⟨m, rfl, -⟩ | ⟨b, m, a, -, ni⟩)
  · rcases kind with k | k | ⟨v, k⟩ | ⟨v, p, d, k⟩ | ⟨v, n, k⟩ <;>
      simp_all [IsCondition, Transition]
  · apply ni
    rcases kind with k | k | ⟨v, rfl⟩ | ⟨v, p, d, rfl⟩ | ⟨v, n, rfl⟩
    · cases e <;> simp_all [IsCondition, Invalidates]
    · cases e <;> simp_all [Transition, Invalidates]
    · simp [Invalidates]
    · simp [Invalidates]
    · simp [Invalidates]

omit [DecidableEq κ] in
/-- A sighting of a movement unknown to the latest reconciliation withdraws the recovered
authority: any event that names the movement other than a fact of the tower's own
transmissions. -/
theorem sighting_withdraws {h b : List (Event κ)} {m : List (Visit κ)} {a : List (Event κ)}
    (latest : LatestRec h b m a) {v : Visit κ} (unknown : ¬ Known m a v) {e : Event κ}
    (names : Names v e) (seen : ¬ ∃ x, e = .move x ∧ TowerFact x.fact) :
    ¬ Recovered (h ++ [e]) := by
  rw [recovered_concat]
  rintro (⟨m', rfl, -⟩ | ⟨b', m', a', w, ni⟩)
  · simp [Names] at names
  · obtain ⟨rfl, rfl, rfl⟩ := latestRec_unique (recWitness_latest w) latest
    apply ni
    cases e with
    | move x =>
      have nt : ¬ TowerFact x.fact := fun t => seen ⟨x, rfl, t⟩
      simp only [Names] at names
      subst names
      exact ⟨nt, unknown⟩
    | note w n => trivial
    | located w =>
      simp only [Names] at names
      subst names
      exact unknown
    | resolved w =>
      simp only [Names] at names
      subst names
      exact unknown
    | responsible w p =>
      simp only [Names] at names
      subst names
      exact .inr unknown
    | contradiction w => trivial
    | transfer w p d => trivial
    | _ => simp [Names] at names

omit [DecidableEq κ] in
/-- Without a new reconciliation, withheld authority stays withheld. -/
theorem withheld_until_reconciled {h : List (Event κ)} (nr : ¬ Recovered h)
    {g : List (Event κ)} (none : ∀ e ∈ g, ¬ IsReconcile e) : ¬ Recovered (h ++ g) := by
  induction g using concat_induction with
  | nil => simpa using nr
  | concat g e ih =>
    rw [forall_concat] at none
    rw [← List.append_assoc, recovered_concat]
    rintro (⟨m, rfl, -⟩ | ⟨b, m, a, w, -⟩)
    · exact none.2 trivial
    · exact ih none.1 ⟨b, m, a, w⟩

omit [DecidableEq κ] in
/-- Only a responsibility that the controlling position takes creates responsibility: no
contact, report, control-transfer decision, or other event does. -/
theorem responsibility_needs_claim {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    (r : Responsible (h ++ [e]) v) :
    Responsible h v ∨ ∃ p, e = .responsible v p ∧ Controls h v p := by
  rcases (responsible_concat h v e).mp r with ⟨p, eq, -, c⟩ | ⟨r', -⟩
  · exact .inr ⟨p, eq, c⟩
  · exact .inl r'

omit [DecidableEq κ] in
/-- A control-transfer decision about a movement withdraws its responsibility, whatever the
decision. -/
theorem transfer_withdraws_responsibility (h : List (Event κ)) (v : Visit κ) (p : Position)
    (d : Transfer) : ¬ Responsible (h ++ [.transfer v p d]) v := by
  rw [responsible_concat]
  rintro (⟨q, eq, -⟩ | ⟨-, -, -, t⟩)
  · cases eq
  · exact t rfl

end

/-! The grant ledger. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
theorem grantsFollow_prefix {h : List (Event κ)} {e : Event κ}
    (g : GrantsFollow (h ++ [e])) : GrantsFollow h := by
  intro b v a eq
  exact g b v (a ++ [e]) (by rw [eq]; simp)

omit [DecidableEq κ] in
theorem ledger_follow {h : List (Event κ)} (g : GrantsFollow h) {v w : Visit κ}
    (gv : ActiveGrant h v) (gw : ActiveGrant h w) (same : v.runway = w.runway) : v = w := by
  induction h using concat_induction generalizing v w with
  | nil => obtain ⟨b, a, eq, -⟩ := gv; simp at eq
  | concat h e ih =>
    have g' := grantsFollow_prefix g
    rw [activeGrant_concat] at gv gw
    by_cases eg : ∃ u, e = .grant u
    · obtain ⟨u, rfl⟩ := eg
      obtain ⟨b', eq, pass⟩ := g h u [] rfl
      have free : ∀ x, x.runway = u.runway → ¬ ActiveGrant h x := by
        intro x run ax
        subst eq
        have ax' : ActiveGrant b' x := by
          rw [activeGrant_concat] at ax
          rcases ax with e | ⟨ax, -⟩
          · cases e
          · exact ax
        exact pass.2.2 ⟨x, run, ax'⟩
      rcases gv with ev | ⟨av, -⟩ <;> rcases gw with ew | ⟨aw, -⟩
      · cases ev
        cases ew
        rfl
      · cases ev
        exact absurd aw (free w same.symm)
      · cases ew
        exact absurd av (free v same)
      · exact ih g' av aw same
    · have gv' : ActiveGrant h v := gv.elim (fun x => absurd ⟨v, x⟩ eg) And.left
      have gw' : ActiveGrant h w := gw.elim (fun x => absurd ⟨w, x⟩ eg) And.left
      exact ih g' gv' gw' same

omit [DecidableEq κ] in
/-- When the host records a grant only directly after a proposed grant for the same movement
that passed, the ledger never holds two grants on one physical runway. -/
theorem ledger_exclusive {h : List (Event κ)} (g : GrantsFollow h) {v w : Visit κ}
    (gv : ActiveGrant h v) (gw : ActiveGrant h w) (same : v.runway = w.runway) : v = w :=
  ledger_follow g gv gw same

omit [DecidableEq κ] in
/-- When the host records every passing proposed grant and no other grant, two proposed grants
on one physical runway pass only with a release of the first between them. -/
theorem passing_exclusive {h b c d : List (Event κ)} (g : GrantsRecorded h) {v w : Visit κ}
    (split : h = b ++ .request v :: c ++ .request w :: d) (pv : Grant b v)
    (pw : Grant (b ++ .request v :: c) w) (same : v.runway = w.runway) :
    Event.release v ∈ c := by
  obtain ⟨c', eq⟩ := g.2 b v (c ++ .request w :: d) (by rw [split]; simp) pv
  cases c with
  | nil => simp at eq
  | cons y c'' =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    refine Classical.byContradiction fun n =>
      pw.2.2 ⟨v, same, b ++ [.request v], c'', by simp, ?_⟩
    intro m
    exact n (List.mem_cons_of_mem _ m)

end

/-! Relevance of movements. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- A movement that any event named stays relevant across any events: losses, closures,
restorations, observations, reports, scans, conditions, and reconciliations keep it. -/
theorem seen_persists {h : List (Event κ)} {v : Visit κ} (u : Seen h v) (g : List (Event κ)) :
    Relevant (h ++ g) v := by
  obtain ⟨e, mem, n⟩ := u
  exact .inr (.inl ⟨e, List.mem_append_left _ mem, n⟩)

omit [DecidableEq κ] in
/-- A reconciliation that does not list a movement that any event named fails: reconciling
previously seen movements loses no new sighting. -/
theorem sighting_kept {h : List (Event κ)} {w : Visit κ} (u : Seen h w) {m : List (Visit κ)}
    (out : w ∉ m) : ¬ Recovered (h ++ [.reconcile m]) := by
  rw [recovered_concat]
  rintro (⟨m', eq, q⟩ | ⟨b, m', a, -, ni⟩)
  · cases eq
    exact out (q.2.1 w (.inr (.inl u)))
  · exact ni trivial

omit [DecidableEq κ] in
/-- When the authority is recovered, every movement of the traffic is either listed by the latest
reconciliation and ready there, or first named after it, and then only by facts of the tower's
own transmissions or as a movement known to the reconciliation.  The completeness of the
record, that every movement of the traffic appears in it, is the separate input condition that
excludes a third case: a movement that the record never names. -/
theorem traffic_accounted {traffic : List (Visit κ)} {h : List (Event κ)}
    (complete : RecordComplete traffic h) (r : Recovered h) :
    ∃ b m a, LatestRec h b m a ∧ Qualifies b m ∧ ∀ v ∈ traffic,
      (v ∈ m ∧ Ready b v) ∨
      ((∀ e ∈ b, ¬ Names v e) ∧ (∃ e ∈ a, Names v e) ∧
        ∀ a₁ e a₂, a = a₁ ++ e :: a₂ → Names v e →
          (∃ x, e = .move x ∧ TowerFact x.fact) ∨ Known m a₁ v) := by
  obtain ⟨b, m, a, w⟩ := r
  refine ⟨b, m, a, recWitness_latest w, w.2.1, fun v mem => ?_⟩
  by_cases before : ∃ e ∈ b, Names v e
  · have rel : Relevant b v := .inr (.inl before)
    have vm := w.2.1.2.1 v rel
    exact .inl ⟨vm, w.2.1.2.2 v vm⟩
  · refine .inr ⟨fun e m n => before ⟨e, m, n⟩, ?_, fun a₁ e a₂ eq names => ?_⟩
    · obtain ⟨e, m, n⟩ := complete v mem
      rw [w.1] at m
      simp only [List.mem_append, List.mem_cons] at m
      rcases m with m | rfl | m
      · exact absurd ⟨e, m, n⟩ before
      · simp [Names] at n
      · exact ⟨e, m, n⟩
    · have ni := w.2.2 a₁ e a₂ eq
      by_cases tf : ∃ x, e = .move x ∧ TowerFact x.fact
      · exact .inl tf
      · refine .inr (Classical.byContradiction fun unknown => ni ?_)
        cases e with
        | move x =>
          simp only [Names] at names
          subst names
          exact ⟨fun t => tf ⟨x, rfl, t⟩, unknown⟩
        | note u n => trivial
        | located u =>
          simp only [Names] at names
          subst names
          exact unknown
        | resolved u =>
          simp only [Names] at names
          subst names
          exact unknown
        | responsible u p =>
          simp only [Names] at names
          subst names
          exact .inr unknown
        | contradiction u => trivial
        | transfer u p d => trivial
        | _ => simp [Names] at names

end

/-! Contradictions. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
theorem freshLocated_judged {h : List (Event κ)} {v : Visit κ} (f : FreshLocated h v) :
    Judged h v := by
  obtain ⟨b, x, a, l, a₁, a₂, rfl, -⟩ := f
  exact ⟨b, x, _, l, by simp⟩

omit [DecidableEq κ] in
theorem freshResponsible_judged {h : List (Event κ)} {v : Visit κ} (f : FreshResponsible h v) :
    Judged h v := by
  obtain ⟨b, x, a, l, a₁, a₂, rfl, -⟩ := f
  exact ⟨b, x, _, l, by simp⟩

omit [DecidableEq κ] in
/-- An event that adds no position evidence or responsibility for the movement settles none of
its contradictions: a resolution alone, a new period, a scan, a declaration of service, or a
report keeps it conflicted. -/
theorem conflicted_step {h : List (Event κ)} {v : Visit κ} (c : Conflicted h v) {e : Event κ}
    (nl : e ≠ .located v) (nr : ∀ p, e ≠ .responsible v p) : Conflicted (h ++ [e]) v := by
  rw [conflicted_iff_fresh] at c ⊢
  obtain ⟨ct, nf⟩ := c
  refine ⟨(contested_concat h v e).mpr (.inl ct), fun ⟨fl, fr⟩ => nf ⟨?_, ?_⟩⟩
  · rcases ((freshLocated_concat h v e).mp fl).2 with f | ⟨eq, -⟩
    · exact f
    · exact absurd eq nl
  · rcases ((freshResponsible_concat h v e).mp fr).2 with f | ⟨⟨p, eq, -⟩, -⟩
    · exact f
    · exact absurd eq (nr p)

omit [DecidableEq κ] in
/-- Without fresh position evidence and a responsibility on the record, a conflict persists
through any events, including resolutions, transitions, scans, and declarations of service. -/
theorem conflict_persists {h : List (Event κ)} {v : Visit κ} (c : Conflicted h v)
    {g : List (Event κ)} (none : ∀ e ∈ g, e ≠ .located v ∧ ∀ p, e ≠ .responsible v p) :
    Conflicted (h ++ g) v := by
  induction g using concat_induction with
  | nil => simpa using c
  | concat g e ih =>
    rw [forall_concat] at none
    rw [← List.append_assoc]
    exact conflicted_step (ih none.1) none.2.1 none.2.2

omit [DecidableEq κ] in
/-- Without a resolution judgment after the latest contradiction, fresh evidence alone settles
nothing: a conflict persists through any events but a resolution. -/
theorem evidence_needs_judgment {h : List (Event κ)} {v : Visit κ} (c : Conflicted h v)
    (nj : ¬ Judged h v) {g : List (Event κ)} (none : ∀ e ∈ g, e ≠ .resolved v) :
    Conflicted (h ++ g) v ∧ ¬ Judged (h ++ g) v := by
  induction g using concat_induction with
  | nil => simpa using ⟨c, nj⟩
  | concat g e ih =>
    rw [forall_concat] at none
    obtain ⟨c', nj'⟩ := ih none.1
    rw [← List.append_assoc]
    have nj'' : ¬ Judged (h ++ g ++ [e]) v := by
      rw [judged_concat]
      rintro ⟨-, j | ⟨eq, -⟩⟩
      · exact nj' j
      · exact none.2 eq
    refine ⟨?_, nj''⟩
    rw [conflicted_iff_fresh] at c' ⊢
    exact ⟨(contested_concat _ v e).mpr (.inl c'.1),
      fun ⟨fl, _⟩ => nj'' (freshLocated_judged fl)⟩

omit [DecidableEq κ] in
theorem controls_other {h : List (Event κ)} {v : Visit κ} {e : Event κ} (n : ¬ TransferOf v e)
    (p : Position) : Controls (h ++ [e]) v p ↔ Controls h v p := by
  have ne : ¬ EffectiveOf v e := fun ef => n (by
    cases e with
    | transfer w q d => cases d <;> simp_all [EffectiveOf, TransferOf]
    | _ => simp_all [EffectiveOf])
  rw [controls_iff_latest, controls_iff_latest, uncertain_concat, latestEffective_concat]
  simp only [forall_concat, ne, not_false_eq_true, and_true, n]
  constructor
  · rintro ⟨u, l | ⟨none, rfl⟩⟩
    · rcases l with eq | l
      · exact absurd (by rw [eq]; rfl) ne
      · exact ⟨fun x => u (.inr x), .inl l⟩
    · exact ⟨fun x => u (.inr x), .inr ⟨none, rfl⟩⟩
  · rintro ⟨u, l | ⟨none, rfl⟩⟩
    · refine ⟨?_, .inl (.inr l)⟩
      rintro (⟨q, rfl⟩ | x)
      · exact n rfl
      · exact u x
    · refine ⟨?_, .inr ⟨none, rfl⟩⟩
      rintro (⟨q, rfl⟩ | x)
      · exact n rfl
      · exact u x

omit [DecidableEq κ] in
/-- A resolution judgment followed by fresh position evidence and a responsibility of the
controlling position settles every contradiction about the movement. -/
theorem resolution_settles {h : List (Event κ)} {v : Visit κ} (c : Contested h v) {p : Position}
    (ctl : Controls h v p) :
    ¬ Conflicted (h ++ [.resolved v, .located v, .responsible v p]) v := by
  have h1 : Judged (h ++ [.resolved v]) v :=
    (judged_concat h v _).mpr ⟨by simp [Contradicts], .inr ⟨rfl, c⟩⟩
  have h2 : FreshLocated (h ++ [.resolved v] ++ [.located v]) v :=
    (freshLocated_concat _ v _).mpr ⟨by simp [Contradicts], .inr ⟨rfl, h1⟩⟩
  have j2 : Judged (h ++ [.resolved v] ++ [.located v]) v :=
    (judged_concat _ v _).mpr ⟨by simp [Contradicts], .inl h1⟩
  have ctl2 : Controls (h ++ [.resolved v] ++ [.located v]) v p := by
    rw [controls_other (by simp [TransferOf]), controls_other (by simp [TransferOf])]
    exact ctl
  have nc : ¬ Contradicts (h ++ [.resolved v] ++ [.located v]) v (.responsible v p) := by
    simp only [Contradicts, true_and, Classical.not_not]
    exact ctl2
  have h3 : FreshResponsible (h ++ [.resolved v] ++ [.located v] ++ [.responsible v p]) v :=
    (freshResponsible_concat _ v _).mpr ⟨nc, .inr ⟨⟨p, rfl, ctl2⟩, j2⟩⟩
  have h4 : FreshLocated (h ++ [.resolved v] ++ [.located v] ++ [.responsible v p]) v :=
    (freshLocated_concat _ v _).mpr ⟨nc, .inl h2⟩
  rw [show h ++ [Event.resolved v, .located v, .responsible v p] =
    h ++ [.resolved v] ++ [.located v] ++ [.responsible v p] by simp, conflicted_iff_fresh]
  exact fun ⟨_, nf⟩ => nf ⟨h4, h3⟩

end

/-! Control of a movement. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- Without a control-transfer decision, the issuing position alone controls the movement: the
source's single position stays the movement's position, and any other position needs the
external control-transfer decision. -/
theorem issuer_controls {h : List (Event κ)} {v : Visit κ} (none : ∀ e ∈ h, ¬ TransferOf v e)
    (p : Position) : Controls h v p ↔ p = v.movement.issuer := by
  have nu : ¬ Uncertain h v := fun ⟨b, q, a, eq, _⟩ =>
    none (.transfer v q .uncertain) (by rw [eq]; simp) rfl
  have ne : ∀ e ∈ h, ¬ EffectiveOf v e := fun e m ef => none e m (by
    cases e with
    | transfer w q d => cases d <;> simp_all [EffectiveOf, TransferOf]
    | _ => simp_all [EffectiveOf])
  rw [controls_iff_latest]
  constructor
  · rintro ⟨-, l | ⟨-, rfl⟩⟩
    · obtain ⟨e, m, ef⟩ := latestEffective_mem l
      exact absurd ef (ne e m)
    · rfl
  · rintro rfl
    exact ⟨nu, .inr ⟨ne, rfl⟩⟩

omit [DecidableEq κ] in
/-- A receiving position that acts for a movement without an effective control transfer
contradicts the record. -/
theorem handover_needs_transfer {h : List (Event κ)} {v : Visit κ}
    (none : ∀ e ∈ h, ¬ TransferOf v e) {p : Position} (other : p ≠ v.movement.issuer) :
    Conflicted (h ++ [.responsible v p]) v := by
  refine ⟨h, .responsible v p, [], by simp, ⟨rfl, fun c => other ((issuer_controls none p).mp c)⟩,
    ?_⟩
  rintro ⟨a₁, a₂, eq, -⟩
  simp at eq

omit [DecidableEq κ] in
/-- An effective control transfer moves control to the receiving position and withdraws the
responsibility, which that position must take anew; an uncertain decision leaves no position in
control. -/
theorem transfer_control (h : List (Event κ)) (v : Visit κ) (p : Position) :
    (∀ q, Controls (h ++ [.transfer v p .effective]) v q ↔ q = p) ∧
      ¬ Responsible (h ++ [.transfer v p .effective]) v ∧
      Uncertain (h ++ [.transfer v p .uncertain]) v ∧
      (∀ q, ¬ Controls (h ++ [.transfer v p .uncertain]) v q) := by
  have l : LatestEffective (h ++ [.transfer v p .effective]) v p :=
    (latestEffective_concat _ _ _ _).mpr (.inl rfl)
  have nu : ¬ Uncertain (h ++ [.transfer v p .effective]) v := by
    rw [uncertain_concat]
    rintro (⟨q, eq⟩ | ⟨-, t⟩)
    · cases eq
    · exact t rfl
  have u : Uncertain (h ++ [.transfer v p .uncertain]) v :=
    (uncertain_concat _ _ _).mpr (.inl ⟨p, rfl⟩)
  refine ⟨fun q => ?_, transfer_withdraws_responsibility h v p .effective, u,
    fun q c => c.1 u⟩
  rw [controls_iff_latest]
  constructor
  · rintro ⟨-, l' | ⟨none, -⟩⟩
    · exact latestEffective_unique l' l
    · exact absurd (show EffectiveOf v (.transfer v p .effective) from rfl) (none _ (by simp))
  · rintro rfl
    exact ⟨nu, .inl l⟩

end

/-! Disputes withhold the authority. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- A conflicted movement or a movement whose control is uncertain is seen: its contradiction or
decision named it. -/
theorem disputed_seen {h : List (Event κ)} {v : Visit κ} (d : Conflicted h v ∨ Uncertain h v) :
    Seen h v := by
  rcases d with ⟨b, x, a, rfl, c, -⟩ | ⟨b, p, a, rfl, -⟩
  · exact ⟨x, by simp, contradicts_names c⟩
  · exact ⟨.transfer v p .uncertain, by simp, rfl⟩

omit [DecidableEq κ] in
/-- A conflicted movement or a movement whose control is uncertain withholds the authority: no
reconciliation can succeed and no recovered authority survives the contradiction or the
decision. -/
theorem disputed_withholds {h : List (Event κ)} (d : Disputed h) : ¬ Recovered h := by
  induction h using concat_induction with
  | nil => exact fun ⟨b, m, a, eq, _⟩ => by simp at eq
  | concat h e ih =>
    intro r
    obtain ⟨v, dv⟩ := d
    rw [recovered_concat] at r
    rcases r with ⟨m, rfl, q⟩ | ⟨b, m, a, w, ni⟩
    · -- the reconciliation leaves contradictions and decisions as they were
      have dv' : Conflicted h v ∨ Uncertain h v := by
        rcases dv with c | u
        · refine .inl (Classical.byContradiction fun nc => ?_)
          have := conflict_persists (h := h) (v := v)
          rw [conflicted_iff_fresh] at c nc
          rw [contested_concat] at c
          rcases c.1 with ct | ct
          · refine nc ⟨ct, fun ⟨fl, fr⟩ => c.2 ⟨?_, ?_⟩⟩
            · exact (freshLocated_concat _ _ _).mpr ⟨by simp [Contradicts], .inl fl⟩
            · exact (freshResponsible_concat _ _ _).mpr ⟨by simp [Contradicts], .inl fr⟩
          · simp [Contradicts] at ct
        · rw [uncertain_concat] at u
          rcases u with ⟨p, eq⟩ | ⟨u, -⟩
          · cases eq
          · exact .inr u
      have rel : Relevant h v := .inr (.inl (disputed_seen dv'))
      obtain ⟨-, r, nc⟩ := q.2.2 v (q.2.1 v rel)
      rcases dv' with c | u
      · exact nc c
      · exact responsible_certain r u
    · apply ih ⟨v, ?_⟩ ⟨b, m, a, w⟩
      rcases dv with c | u
      · refine .inl ?_
        rw [conflicted_iff_fresh] at c ⊢
        obtain ⟨ct, nf⟩ := c
        have nce : ¬ Contradicts h v e := by
          intro ce
          apply ni
          cases e with
          | contradiction w => trivial
          | responsible w p =>
            simp only [Contradicts] at ce
            obtain ⟨rfl, nc⟩ := ce
            exact .inl nc
          | _ => simp [Contradicts] at ce
        rcases (contested_concat h v e).mp ct with ct' | ce
        · refine ⟨ct', fun ⟨fl, fr⟩ => nf ⟨?_, ?_⟩⟩
          · exact (freshLocated_concat _ _ _).mpr ⟨nce, .inl fl⟩
          · exact (freshResponsible_concat _ _ _).mpr ⟨nce, .inl fr⟩
        · exact absurd ce nce
      · refine .inr ?_
        rcases (uncertain_concat h v e).mp u with ⟨p, rfl⟩ | ⟨u', -⟩
        · exact absurd trivial ni
        · exact u'

end

/-! Proposed grants, instructions, reports, and scans. -/

section
variable [DecidableEq κ]

omit [DecidableEq κ] in
theorem conflicted_quiet {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    (nc : ¬ Contradicts h v e) (nl : e ≠ .located v) (nr : ∀ p, e ≠ .responsible v p) :
    Conflicted (h ++ [e]) v ↔ Conflicted h v := by
  rw [conflicted_iff_fresh, conflicted_iff_fresh, contested_concat, freshLocated_concat,
    freshResponsible_concat]
  simp only [nc, or_false, not_false_eq_true, true_and]
  constructor
  · rintro ⟨ct, nf⟩
    refine ⟨ct, fun ⟨fl, fr⟩ => nf ⟨.inl fl, .inl fr⟩⟩
  · rintro ⟨ct, nf⟩
    refine ⟨ct, fun ⟨fl, fr⟩ => nf ⟨?_, ?_⟩⟩
    · rcases fl with f | ⟨eq, -⟩
      · exact f
      · exact absurd eq nl
    · rcases fr with f | ⟨⟨p, eq, -⟩, -⟩
      · exact f
      · exact absurd eq (nr p)

/-- A scan and a proposed grant change no status, duty, relevance, or ledger record: a scan
alone discharges nothing, and a proposed grant is neither an instruction nor a grant. -/
theorem quiet_events (h : List (Event κ)) (e : Event κ) (k : e = .scan ∨ ∃ v, e = .request v) :
    (∀ st, Holds (h ++ [e]) st ↔ Holds h st) ∧ (∀ w, Obligated (h ++ [e]) w ↔ Obligated h w) ∧
      (∀ w, Relevant (h ++ [e]) w ↔ Relevant h w) ∧
      (∀ w, ActiveGrant (h ++ [e]) w ↔ ActiveGrant h w) := by
  have nt : ¬ Transition e := by rcases k with rfl | ⟨v, rfl⟩ <;> simp [Transition]
  have nm : ∀ x, e ≠ .move x := by rcases k with rfl | ⟨v, rfl⟩ <;> simp
  have nn : ∀ w, ¬ Names w e := by rcases k with rfl | ⟨v, rfl⟩ <;> simp [Names]
  have on : ServiceOn (h ++ [e]) ↔ ServiceOn h := by
    rw [serviceOn_concat]
    rcases k with rfl | ⟨v, rfl⟩ <;> simp [Transition]
  have lost : Lost (h ++ [e]) ↔ Lost h := by
    rw [lost_concat]
    rcases k with rfl | ⟨v, rfl⟩ <;> simp [Transition]
  have recov : Recovered (h ++ [e]) ↔ Recovered h := by
    rw [recovered_concat]
    constructor
    · rintro (⟨m, eq, -⟩ | ⟨b, m, a, w, -⟩)
      · rcases k with rfl | ⟨v, rfl⟩ <;> cases eq
      · exact ⟨b, m, a, w⟩
    · rintro ⟨b, m, a, w⟩
      refine .inr ⟨b, m, a, w, ?_⟩
      rcases k with rfl | ⟨v, rfl⟩ <;> simp [Invalidates]
  have dis : Disputed (h ++ [e]) ↔ Disputed h := by
    unfold Disputed
    refine exists_congr fun w => or_congr ?_ ?_
    · exact conflicted_quiet (by rcases k with rfl | ⟨v, rfl⟩ <;> simp [Contradicts])
        (by rcases k with rfl | ⟨v, rfl⟩ <;> simp) (by rcases k with rfl | ⟨v, rfl⟩ <;> simp)
    · rw [uncertain_concat]
      rcases k with rfl | ⟨v, rfl⟩ <;> simp [TransferOf]
  refine ⟨fun st => ?_, fun w => nonmove_keeps h e nm w, fun w => ?_, fun w => ?_⟩
  · cases st <;> simp only [Holds, on, lost, recov, dis]
  · unfold Relevant
    rw [nonmove_keeps h e nm w, seen_concat, activeGrant_concat]
    rcases k with rfl | ⟨v, rfl⟩ <;> simp [Names]
  · rw [activeGrant_concat]
    rcases k with rfl | ⟨v, rfl⟩ <;> simp

/-- An observed instruction opens the movement's duty and records no grant; a reported movement
opens no duty and makes the movement relevant. -/
theorem instruction_and_report (h : List (Event κ)) (v : Visit κ) (n : Note) :
    Obligated (h ++ [.move ⟨v, .issued⟩]) v ∧
      (∀ w, ActiveGrant (h ++ [.move ⟨v, .issued⟩]) w ↔ ActiveGrant h w) ∧
      (∀ w, Obligated (h ++ [.note v n]) w ↔ Obligated h w) ∧
      Relevant (h ++ [.note v n]) v := by
  refine ⟨?_, fun w => by rw [activeGrant_concat]; simp, nonmove_keeps h _ (by simp),
    .inr (.inl ⟨.note v n, by simp, rfl⟩)⟩
  rw [← obligation_spec, run_concat, step_slots, slot_duty]
  simp [dutyStep, Issued.next, Issued.Flags.unresolved]

end

/-! Return to service. -/

section
variable [DecidableEq κ]

/-- The position evidence of a list of movements and a responsibility taken by the position
`pos v` for each. -/
def evidence (m : List (Visit κ)) (pos : Visit κ → Position) : List (Event κ) :=
  m.map Event.located ++ m.map fun v => Event.responsible v (pos v)

omit [DecidableEq κ] in
theorem mem_evidence {m : List (Visit κ)} {pos : Visit κ → Position} {e : Event κ}
    (mem : e ∈ evidence m pos) : ∃ w ∈ m, e = .located w ∨ e = .responsible w (pos w) := by
  simp only [evidence, List.mem_append, List.mem_map] at mem
  rcases mem with ⟨w, wm, rfl⟩ | ⟨w, wm, rfl⟩
  · exact ⟨w, wm, .inl rfl⟩
  · exact ⟨w, wm, .inr rfl⟩

/-- Evidence events keep the service, the duties, the control of every listed movement, and
the absence of its conflicts, and name only listed movements. -/
theorem evidence_inert {h : List (Event κ)} {m : List (Visit κ)} {pos : Visit κ → Position}
    (ctl : ∀ v ∈ m, Controls h v (pos v)) (calm : ∀ v ∈ m, ¬ Conflicted h v) (l : List (Event κ))
    (sub : ∀ e ∈ l, e ∈ evidence m pos) :
    (ServiceOn (h ++ l) ↔ ServiceOn h) ∧ (∀ v, Obligated (h ++ l) v ↔ Obligated h v) ∧
      (∀ v ∈ m, Controls (h ++ l) v (pos v)) ∧ (∀ v ∈ m, ¬ Conflicted (h ++ l) v) ∧
      (∀ v, Relevant (h ++ l) v → Relevant h v ∨ v ∈ m) := by
  induction l using concat_induction with
  | nil =>
    simp only [List.append_nil, implies_true, true_and]
    exact ⟨ctl, calm, fun v r => .inl r⟩
  | concat l e ih =>
    rw [forall_concat] at sub
    obtain ⟨on, ob, ct, ca, un⟩ := ih (fun e m => sub.1 e m)
    obtain ⟨w, wm, ew⟩ := mem_evidence sub.2
    have nt : ¬ Transition e := by rcases ew with rfl | rfl <;> simp [Transition]
    have nT : ∀ v, ¬ TransferOf v e := fun v => by rcases ew with rfl | rfl <;> simp [TransferOf]
    rw [← List.append_assoc]
    refine ⟨?_, fun v => ?_, fun v vm => ?_, fun v vm => ?_, fun v u => ?_⟩
    · rw [serviceOn_concat, on]
      rcases ew with rfl | rfl <;> simp [Transition]
    · rw [nonmove_keeps _ e (by rcases ew with rfl | rfl <;> simp), ob]
    · rw [controls_other (nT v)]
      exact ct v vm
    · have nc : ¬ Contradicts (h ++ l) v e := by
        rcases ew with rfl | rfl
        · simp [Contradicts]
        · simp only [Contradicts, not_and, Classical.not_not]
          rintro rfl
          exact ct w wm
      by_cases nl : e = .located v
      · intro c
        rw [conflicted_iff_fresh, contested_concat] at c
        apply ca v vm
        rw [conflicted_iff_fresh]
        refine ⟨c.1.resolve_right nc, fun ⟨fl, fr⟩ => c.2 ⟨?_, ?_⟩⟩
        · exact (freshLocated_concat _ _ _).mpr ⟨nc, .inl fl⟩
        · exact (freshResponsible_concat _ _ _).mpr ⟨nc, .inl fr⟩
      · by_cases nr : ∃ p, e = .responsible v p
        · intro c
          rw [conflicted_iff_fresh, contested_concat] at c
          apply ca v vm
          rw [conflicted_iff_fresh]
          refine ⟨c.1.resolve_right nc, fun ⟨fl, fr⟩ => c.2 ⟨?_, ?_⟩⟩
          · exact (freshLocated_concat _ _ _).mpr ⟨nc, .inl fl⟩
          · exact (freshResponsible_concat _ _ _).mpr ⟨nc, .inl fr⟩
        · rw [conflicted_quiet nc nl fun p eq => nr ⟨p, eq⟩]
          exact ca v vm
    · rcases u with o | u | g
      · exact un v (.inl ((nonmove_keeps _ e (by rcases ew with rfl | rfl <;> simp) v).mp o))
      · rcases (seen_concat _ v e).mp u with u | n
        · exact un v (.inr (.inl u))
        · rcases ew with rfl | rfl <;> simp only [Names] at n <;> subst n <;> exact .inr wm
      · rcases (activeGrant_concat _ v e).mp g with eq | ⟨g, -⟩
        · rcases ew with rfl | rfl <;> cases eq
        · exact un v (.inr (.inr g))

omit [DecidableEq κ] in
theorem located_tail {x y : List (Event κ)} {v : Visit κ} (on : ServiceOn x)
    (quiet : ∀ e ∈ y, ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ Observes v e) :
    Located (x ++ .located v :: y) v :=
  ⟨x, y, rfl, on, quiet⟩

omit [DecidableEq κ] in
theorem responsible_tail {x y : List (Event κ)} {v : Visit κ} {p : Position} (on : ServiceOn x)
    (ctl : Controls x v p) (quiet : ∀ e ∈ y, ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ TransferOf v e) :
    Responsible (x ++ .responsible v p :: y) v :=
  ⟨x, p, y, rfl, on, ctl, quiet⟩

/-- The conditions for a return to service within a period: while service operates, fresh
position evidence of every movement of a list that contains every relevant movement, and a
responsibility for each taken by the position that controls it, followed by a reconciliation
with that list, recover the authority, provided that no listed movement is conflicted. -/
theorem return_in_period (h : List (Event κ)) (m : List (Visit κ)) (pos : Visit κ → Position)
    (on : ServiceOn h) (cover : ∀ v, Relevant h v → v ∈ m)
    (ctl : ∀ v ∈ m, Controls h v (pos v)) (calm : ∀ v ∈ m, ¬ Conflicted h v) :
    Recovered (h ++ evidence m pos ++ [.reconcile m]) := by
  obtain ⟨on', ob, ct, ca, un⟩ := evidence_inert ctl calm (evidence m pos) (fun e x => x)
  have quiet : ∀ e ∈ evidence m pos, ¬ Transition e ∧ ¬ IsCondition e ∧
      (∀ v, ¬ Observes v e) ∧ (∀ v, ¬ TransferOf v e) := by
    intro e mem
    obtain ⟨w, -, rfl | rfl⟩ := mem_evidence mem <;> simp [Transition, IsCondition, Observes,
      TransferOf]
  rw [recovered_concat]
  refine .inl ⟨m, rfl, on'.mpr on, fun v r => ?_, fun v vm => ⟨?_, ?_, ca v vm⟩⟩
  · rcases un v r with r | vm
    · exact cover v r
    · exact vm
  · -- the position determination of `v` in the evidence, with only evidence after it
    have mem : Event.located v ∈ evidence m pos := by simp [evidence, vm]
    obtain ⟨x, y, eq⟩ := List.append_of_mem mem
    rw [eq, ← List.append_assoc]
    refine located_tail ?_ fun e ey => ?_
    · have := (evidence_inert ctl calm x (fun e ex => by rw [eq]; simp [ex])).1
      exact this.mpr on
    · have q := quiet e (by rw [eq]; simp [ey])
      exact ⟨q.1, q.2.1, q.2.2.1 v⟩
  · have mem : Event.responsible v (pos v) ∈ evidence m pos :=
      List.mem_append_right _ (List.mem_map.mpr ⟨v, vm, rfl⟩)
    obtain ⟨x, y, eq⟩ := List.append_of_mem mem
    rw [eq, ← List.append_assoc]
    have inert := evidence_inert ctl calm x (fun e ex => by rw [eq]; simp [ex])
    refine responsible_tail (inert.1.mpr on) (inert.2.2.1 v vm) fun e ey => ?_
    have q := quiet e (by rw [eq]; simp [ey])
    exact ⟨q.1, q.2.1, q.2.2.2 v⟩

end

end Demos.ATC.Tower
