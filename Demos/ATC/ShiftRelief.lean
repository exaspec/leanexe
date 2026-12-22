module

public import Demos.ATC.ShiftAuthority
public import Demos.ATC.ReliefExport

@[expose] public section

/-! One position relief in a mixed history.  The caller supplies the specialists, a complete
question roster, and the acts denoted by each local observation.  A single observation can
record several judgments.  A grant or release subject to this rule requires completion after
the first relief observation.  This extra restriction is a project choice. -/

namespace Demos.ATC.Shift.Changeover

open Ledger Relief Wasm LeanExe.Pipeline

variable {α : Type}

structure Plan (α : Type) where
  setup : Setup
  valid : setupOk setup = true
  roster : List UInt64
  positive : ∀ q ∈ roster, q ≠ 0
  read : α → Option (List Act)

def Plan.project (c : Plan α) : Entry α → Option (List Act)
  | .evidence (.localEvent x _) => c.read x
  | _ => none

abbrev Book := EpisodeWords × (UInt64 → QuestionWords)

def emptyBook : Book := (encodeEpisode Episode.blank, fun q => encodeQuestion (Question.blank q))

def writeAct (s : Setup) (b : Book) (a : Act) : Book :=
  let w := encodeAct (normAct a)
  ((Relief.update s b.1 w).1, fun q => (track s (b.2 q) w).1)

def book (s : Setup) (h : List Act) : Book :=
  (runWords s h, fun q => questionWords s q h)

theorem batch (s : Setup) (as : List Act) (h : List Act) :
    as.foldl (writeAct s) (book s h) = book s (as.reverse ++ h) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (a :: h)

def status : Grade → Result
  | .met => .met
  | .failed => .failed
  | .pending => .pending
  | .unknown => .unknown
  | .inconsistent => .inconsistent

def answer (c : Plan α) (b : Book) : Result :=
  let values := c.roster.map fun q => (questionStanding (b.2 q)).1
  status (gradeOf (answerRelief b.1 (combineAll values)).1)

theorem answer_eq (c : Plan α) (h : List Act) :
    answer c (book c.setup h) = status (relief c.setup c.roster h) := by
  unfold answer book
  dsimp only
  rw [roster_words c.setup c.valid c.roster c.positive, runWords_spec c.setup c.valid,
    answerRelief_values]
  dsimp only
  rw [gradeOf_word, relief_eq, questionsGrade_eq]

def observe (c : Plan α) (b : Option Book) (as : List Act) : Option Book :=
  some (as.foldl (writeAct c.setup) (b.getD emptyBook))

def monitor (c : Plan α) : Monitor (Entry α) (List Act) (Option Book) :=
  ⟨c.project, none, observe c, fun b => (b.map (answer c)).getD .met⟩

def review (c : Plan α) (h : List (List Act)) : Result :=
  if h.isEmpty then .met else status (relief c.setup c.roster h.flatten.reverse)

def snapshot (c : Plan α) (h : List (List Act)) : Option Book :=
  if h.isEmpty then none else some (book c.setup h.flatten.reverse)

theorem meaning (c : Plan α) : (monitor c).Meaning (review c) := by
  refine ⟨fun h b => b = snapshot c h, rfl, ?_, ?_⟩
  · rintro h b as rfl
    have prev : (snapshot c h).getD emptyBook = book c.setup h.flatten.reverse := by
      cases h <;> rfl
    change observe c (snapshot c h) as = snapshot c (h ++ [as])
    unfold observe
    rw [prev, batch]
    simp [snapshot, List.flatten_append]
  · rintro h b rfl
    cases h with
    | nil => rfl
    | cons a h => exact answer_eq c _

def rule (c : Plan α) : Rule α :=
  ⟨List Act, Option Book, monitor c, review c, meaning c⟩

def Plan.acts (c : Plan α) (s : State α) := s.seen.filterMap c.project

theorem completed (c : Plan α) {h : List (List Act)} (started : h ≠ []) :
    review c h = .met ↔ Completed c.setup c.roster h.flatten.reverse := by
  rw [review, ite_eq_right (by simpa using started), ← relief_met]
  cases relief c.setup c.roster h.flatten.reverse <;> simp [status]

theorem grant (c : Plan α) (p : Policy α) (k : UInt64)
    (included : rule c ∈ p.rules .grant k) (es : List (Event α)) (ext : List UInt64)
    (complete : Bool) (inv : Inventory) (started : c.acts (Shift.run p es) ≠ [])
    (allowed : (step p (Shift.run p es) (.propose k ext complete inv)).2 = 2) :
    Completed c.setup c.roster (c.acts (Shift.run p es)).flatten.reverse ∧
    ¬ Active p.bind (records (Shift.run p es)) (p.bind k).runway ∧
    ∀ j, (p.bind j).runway = (p.bind k).runway → ¬ Open (records (Shift.run p es)) j := by
  obtain ⟨-, -, met, free⟩ := (grant_iff p es k ext complete inv).mp allowed
  exact ⟨(completed c started).mp (met.1 _ included), free⟩

theorem release (c : Plan α) (p : Policy α) (k : UInt64)
    (included : rule c ∈ p.rules .release k) (es : List (Event α)) (inv : Inventory)
    (started : c.acts (Shift.run p es) ≠ [])
    (allowed : (step p (Shift.run p es) (.reconcile k inv)).2 = 3) :
    Completed c.setup c.roster (c.acts (Shift.run p es)).flatten.reverse ∧
    Outstanding (records (Shift.run p es)) k := by
  obtain ⟨held, met⟩ := (release_iff p es k inv).mp allowed
  exact ⟨(completed c started).mp (met.1 _ included), held⟩

theorem calls (c : Plan α) (env : HostEnv Unit) (store : Store Unit) (p : Policy α)
    (es : List (Event α)) :
    let as := (c.acts (Shift.run p es)).flatten
    Calls Relief.compiled.module env store c.setup c.roster [] as ∧
    Queries Relief.compiled.module env store c.setup c.roster as.reverse :=
  ⟨calls_from env store _ c.valid _ c.positive _ _, queries env store _ _ c.positive _⟩

theorem retains (c : Plan α) (p : Policy α) (k : UInt64)
    (included : rule c ∈ p.rules .release k) (es : List (Event α)) (x : Event α)
    (started : c.acts (Shift.run p es) ≠ [])
    (openReview : ¬ Completed c.setup c.roster (c.acts (Shift.run p es)).flatten.reverse) :
    let prior := records (Shift.run p es)
    let later := records (Shift.run p (es ++ [x]))
    (Holds prior k → Holds later k) ∧ (Open prior k → Open later k) := by
  apply preserve
  rintro inv rfl ok
  exact openReview (release c p k included es inv started ok).1

/-- Later answers cannot supply a missing condition at assumption.  For this episode the
restriction applies across arbitrary subsequent interleavings of the shift record. -/
theorem late (c : Plan α) (p : Policy α) (es more : List (Event α))
    (started : c.acts (Shift.run p es) ≠ [])
    (attempt : Attempted c.setup (c.acts (Shift.run p es)).flatten.reverse)
    (missing : ¬ Endorsable c.setup c.roster (c.acts (Shift.run p es)).flatten.reverse) :
    (monitor c).eval (Shift.run p (es ++ more)).seen ≠ .met := by
  obtain ⟨rest, e, -⟩ := history_prefix p es more
  rw [Composite.eval_meaning (meaning c), e, List.filterMap_append]
  intro met
  have nonempty : c.acts (Shift.run p es) ++ rest.filterMap c.project ≠ [] := by
    simp [started]
  have ok := ((completed c nonempty).mp met).endorsed
  rw [← assumption_met, List.flatten_append, List.reverse_append,
    run_assumption_kept _ _ _ attempt] at ok
  exact missing ((assumption_met ..).mp ok)

namespace Examples

open Relief.Cases

def desk : Plan (List Act) :=
  ⟨crew, by decide, Relief.Cases.roster, by decide, some⟩

def packet (as : List Act) : Entry (List Act) := .evidence (.localEvent as .unchanged)

theorem outcomes (other : Entry (List Act)) (skip : desk.project other = none) :
    (monitor desk).eval [other] = .met ∧
    (monitor desk).eval [packet full, other] = .met ∧
    (monitor desk).eval [other, packet lateAnswer] = .failed := by
  simp only [Composite.eval_meaning (meaning desk)]
  change review desk ([other].filterMap desk.project) = .met ∧
    review desk ([packet full, other].filterMap desk.project) = .met ∧
    review desk ([other, packet lateAnswer].filterMap desk.project) = .failed
  have pack (xs : List Act) : desk.project (packet xs) = some xs := rfl
  simp only [List.filterMap_cons, List.filterMap_nil, skip, pack]
  refine ⟨rfl, ?_, ?_⟩
  · simpa [review, desk, after, status] using
      congrArg status ((relief_met _ _ _).mpr complete_conditions)
  · have no : relief crew Relief.Cases.roster (after lateAnswer) = .failed :=
      congrArg Prod.snd premature_then_late_answer.2.2.2.1
    simpa [review, desk, after, status] using congrArg status no

end Examples

end Demos.ATC.Shift.Changeover
