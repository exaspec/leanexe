module

public import Demos.ATC.ReliefVerified
public import Verified.Call

@[expose] public section

/-! The calls of `atcRelief.wasm`.  The call theorems state each export's run on every argument
vector.  `Interface` states the module's exports, types, and initial store and the runs of its
calls, `Behavior` the results on arbitrary words, and `Series` the agreement of the host's calls
over any history with the specification after every act.

The module keeps no state between calls.  The host keeps the episode words and the words of each
question of its roster.  It starts from the words of the blank records (`Episode.blank`, and
`Question.blank q` for each question `q`), and for each act, in the order in which the acts
happened, it calls `update` with the setup's words, the episode words, and the words of the act in
canonical form, and `track` with the setup's words, the words of each question of the roster, and
the same act words, and keeps the returned words.  A question that the host adds to its roster
later receives every act from the first.  At any point the host may query: `assess` for each
finding, `questionStanding` and `questionProgress` for each question, `combine` over the
`questionStanding` replies of the roster from the grade word 0, `answerAssumption` and
`answerRelief` with the episode words and that combined grade word, and `attempt`.  A query
records nothing.  On the words of this procedure every call returns code 0 (`Series`); any other
code shows that the host's words departed from it, and from then on no theorem relates them to
the specification.  The trusted inputs of `Demos/ATC/ReliefSpec.lean` apply unchanged; in
particular the roster is the host's evidence of the questions before the attempt, and the module
never sees a question that the host leaves out of it.  No call reads or returns a runway's words,
and no reply discharges a runway duty. -/

namespace Demos.ATC.Relief

open Wasm LeanExe.Pipeline

/-- Every run of function 75, `update`, returns `out`, the episode words and the code, and
keeps the store. -/
def Updated (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : Setup)
    (e : EpisodeWords) (x : ActWords) (out : EpisodeWords × UInt64) : Prop :=
  Runs false env mod 75 store ((s.list ++ e.list ++ x.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 76, `track`, returns `out`, the question words and the code. -/
def Tracked (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : Setup)
    (q : QuestionWords) (x : ActWords) (out : QuestionWords × UInt64) : Prop :=
  Runs false env mod 76 store ((s.list ++ q.list ++ x.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 77, `assess`, returns `out`, the grade word and the code. -/
def Assessed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (e : EpisodeWords)
    (f : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 77 store ((e.list ++ [f]).map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 78, `questionStanding`, returns `out`, the grade word and the code. -/
def Standing (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (q : QuestionWords)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 78 store (q.list.map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 79, `questionProgress`, returns `out`, the grade word and the code. -/
def Progressed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (q : QuestionWords)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 79 store (q.list.map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 80, `combine`, returns `out`, the grade word and the code. -/
def Combined (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (g k : UInt64)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 80 store [.i64 k, .i64 g] fun final vs =>
    final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 81, `answerAssumption`, returns `out`, the grade word and the code. -/
def AnsweredAssumption (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (e : EpisodeWords) (g : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 81 store ((e.list ++ [g]).map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 82, `answerRelief`, returns `out`, the grade word and the code. -/
def AnsweredRelief (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (e : EpisodeWords) (g : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 82 store ((e.list ++ [g]).map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 83, `attempt`, returns `out`, the observation and the code. -/
def Attempt (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (e : EpisodeWords)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 83 store (e.list.map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

theorem updateCall (env : HostEnv Unit) (store : Store Unit) (s : Setup) (e : EpisodeWords)
    (x : ActWords) : Updated compiled.module env store s e x (update s e x) := by
  have h := compiled.update.pure env store (s, e, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem trackCall (env : HostEnv Unit) (store : Store Unit) (s : Setup) (q : QuestionWords)
    (x : ActWords) : Tracked compiled.module env store s q x (track s q x) := by
  have h := compiled.track.pure env store (s, q, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem assessCall (env : HostEnv Unit) (store : Store Unit) (e : EpisodeWords) (f : UInt64) :
    Assessed compiled.module env store e f (assess e f) := by
  have h := compiled.assess.pure env store (e, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem standingCall (env : HostEnv Unit) (store : Store Unit) (q : QuestionWords) :
    Standing compiled.module env store q (questionStanding q) := by
  have h := compiled.questionStanding.pure env store q
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem progressCall (env : HostEnv Unit) (store : Store Unit) (q : QuestionWords) :
    Progressed compiled.module env store q (questionProgress q) := by
  have h := compiled.questionProgress.pure env store q
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem combineCall (env : HostEnv Unit) (store : Store Unit) (g k : UInt64) :
    Combined compiled.module env store g k (combine g k) := by
  have c := compiled.combine.pure env store (g, k)
  refine c.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem assumptionCall (env : HostEnv Unit) (store : Store Unit) (e : EpisodeWords) (g : UInt64) :
    AnsweredAssumption compiled.module env store e g (answerAssumption e g) := by
  have c := compiled.answerAssumption.pure env store (e, g)
  refine c.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem reliefCall (env : HostEnv Unit) (store : Store Unit) (e : EpisodeWords) (g : UInt64) :
    AnsweredRelief compiled.module env store e g (answerRelief e g) := by
  have c := compiled.answerRelief.pure env store (e, g)
  refine c.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem attemptCall (env : HostEnv Unit) (store : Store Unit) (e : EpisodeWords) :
    Attempt compiled.module env store e (attempt e) := by
  have c := compiled.attempt.pure env store e
  refine c.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "update", 75), (0, "track", 76),
    (0, "assess", 77), (0, "questionStanding", 78),
    (0, "questionProgress", 79), (0, "combine", 80),
    (0, "answerAssumption", 81), (0, "answerRelief", 82),
    (0, "attempt", 83), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "update" = some 75 ∧ mod.findExport "track" = some 76 ∧
    mod.findExport "assess" = some 77 ∧
    mod.findExport "questionStanding" = some 78 ∧
    mod.findExport "questionProgress" = some 79 ∧
    mod.findExport "combine" = some 80 ∧
    mod.findExport "answerAssumption" = some 81 ∧
    mod.findExport "answerRelief" = some 82 ∧
    mod.findExport "attempt" = some 83 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[75]? =
      some ⟨List.replicate 56 .i64, List.replicate 48 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[76]? =
      some ⟨List.replicate 15 .i64, List.replicate 7 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[77]? =
      some ⟨List.replicate 48 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[78]? =
      some ⟨List.replicate 6 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[79]? =
      some ⟨List.replicate 6 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[80]? =
      some ⟨List.replicate 2 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[81]? =
      some ⟨List.replicate 48 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[82]? =
      some ⟨List.replicate 48 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[83]? =
      some ⟨List.replicate 47 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store s e x, Updated mod env store s e x (update s e x)) ∧
    (∀ env store s q x, Tracked mod env store s q x (track s q x)) ∧
    (∀ env store e f, Assessed mod env store e f (assess e f)) ∧
    (∀ env store q, Standing mod env store q (questionStanding q)) ∧
    (∀ env store q, Progressed mod env store q (questionProgress q)) ∧
    (∀ env store g k, Combined mod env store g k (combine g k)) ∧
    (∀ env store e g, AnsweredAssumption mod env store e g (answerAssumption e g)) ∧
    (∀ env store e g, AnsweredRelief mod env store e g (answerRelief e g)) ∧
    ∀ env store e, Attempt mod env store e (attempt e)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial, updateCall, trackCall,
    assessCall, standingCall, progressCall, combineCall, assumptionCall, reliefCall,
    attemptCall⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Arbitrary words -/

def IsSetup (s : Setup) : Prop := s.outgoing ≠ 0 ∧ s.incoming ≠ 0 ∧ s.outgoing ≠ s.incoming

def IsEpisode (w : EpisodeWords) : Prop := ∃ e, encodeEpisode e = w

/-- The words of a canonical act: every word in range, and every field that the tag does not
read is 0. -/
def IsAct (w : ActWords) : Prop := ∃ a, normAct a = a ∧ encodeAct a = w

def IsQuestion (w : QuestionWords) : Prop := ∃ r : Question, encodeQuestion r = w ∧ r.id ≠ 0

def IsFinding (w : UInt64) : Prop := ∃ f, findingWord f = w

def IsGrade (w : UInt64) : Prop := ∃ g, gradeWord g = w

theorem isSetup_iff {s : Setup} : IsSetup s ↔ setupOk s = true := setupOk_iff.symm
theorem isEpisode_iff {w : EpisodeWords} : IsEpisode w ↔ episodeOk w = true :=
  episodeOk_iff.symm
theorem isAct_iff {w : ActWords} : IsAct w ↔ actOk w = true := actOk_iff.symm
theorem isQuestion_iff {w : QuestionWords} : IsQuestion w ↔ questionOk w = true :=
  questionOk_iff.symm
theorem isFinding_iff {w : UInt64} : IsFinding w ↔ findingOk w = true := findingOk_iff.symm
theorem isGrade_iff {w : UInt64} : IsGrade w ↔ gradeOk w = true := gradeOk_iff.symm

/-- The reply of `update` to any words: code 1, 2, or 3 for the first of the setup, the episode
words, and the act words that is malformed, with the episode words as received, and otherwise
code 0 with the words of the source record after the act. -/
structure UpdateRaw (s : Setup) (e : EpisodeWords) (x : ActWords)
    (out : EpisodeWords × UInt64) : Prop where
  setup : out.2 = 1 ↔ ¬ IsSetup s
  episode : out.2 = 2 ↔ IsSetup s ∧ ¬ IsEpisode e
  act : out.2 = 3 ↔ IsSetup s ∧ IsEpisode e ∧ ¬ IsAct x
  valid : out.2 = 0 ↔ IsSetup s ∧ IsEpisode e ∧ IsAct x
  malformed : out.2 ≠ 0 → out.1 = e
  source : ∀ e' a, IsSetup s → encodeEpisode e' = e → encodeAct (normAct a) = x →
    out = (encodeEpisode (advance s e' a), 0)

/-- The reply of `track` to any words: code 1, 4, or 3 for the first of the setup, the question
words, and the act words that is malformed, with the question words as received, and otherwise
code 0 with the words of the source question record after the act. -/
structure TrackRaw (s : Setup) (q : QuestionWords) (x : ActWords)
    (out : QuestionWords × UInt64) : Prop where
  setup : out.2 = 1 ↔ ¬ IsSetup s
  question : out.2 = 4 ↔ IsSetup s ∧ ¬ IsQuestion q
  act : out.2 = 3 ↔ IsSetup s ∧ IsQuestion q ∧ ¬ IsAct x
  valid : out.2 = 0 ↔ IsSetup s ∧ IsQuestion q ∧ IsAct x
  malformed : out.2 ≠ 0 → out.1 = q
  source : ∀ r a, IsSetup s → encodeQuestion r = q → r.id ≠ 0 → encodeAct (normAct a) = x →
    out = (encodeQuestion (advanceQuestion s r a), 0)

/-- The reply of `assess` to any words: code 2 or 5 for malformed episode or finding words, with
the grade word 3, and otherwise code 0 with the word of the source grade. -/
structure AssessRaw (e : EpisodeWords) (f : UInt64) (out : UInt64 × UInt64) : Prop where
  episode : out.2 = 2 ↔ ¬ IsEpisode e
  finding : out.2 = 5 ↔ IsEpisode e ∧ ¬ IsFinding f
  valid : out.2 = 0 ↔ IsEpisode e ∧ IsFinding f
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ e' f', encodeEpisode e' = e → findingWord f' = f → out = (gradeWord (grade f' e'), 0)

/-- The reply of `questionStanding` or `questionProgress` to any words: code 4 with the grade
word 3 for malformed question words, and otherwise code 0 with the word of `pick` of the source
question record. -/
structure QuestionRaw (pick : Question → Grade) (q : QuestionWords) (out : UInt64 × UInt64) :
    Prop where
  question : out.2 = 4 ↔ ¬ IsQuestion q
  valid : out.2 = 0 ↔ IsQuestion q
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ r, encodeQuestion r = q → r.id ≠ 0 → out = (gradeWord (pick r), 0)

/-- The reply of `combine` to any words: code 6 with the grade word 3 unless both words are
grade words, and otherwise code 0 with the word of the worse grade. -/
structure CombineRaw (g k : UInt64) (out : UInt64 × UInt64) : Prop where
  grade : out.2 = 6 ↔ ¬ (IsGrade g ∧ IsGrade k)
  valid : out.2 = 0 ↔ IsGrade g ∧ IsGrade k
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ g' k', gradeWord g' = g → gradeWord k' = k → out = (gradeWord (g'.worse k'), 0)

/-- The reply of `answerAssumption` or `answerRelief` to any words: code 2 or 6 for malformed
episode or grade words, with the grade word 3, and otherwise code 0 with the word of `answer` of
the source record and grade. -/
structure AnswerRaw (answer : Episode → Grade → Grade) (e : EpisodeWords) (g : UInt64)
    (out : UInt64 × UInt64) : Prop where
  episode : out.2 = 2 ↔ ¬ IsEpisode e
  grade : out.2 = 6 ↔ IsEpisode e ∧ ¬ IsGrade g
  valid : out.2 = 0 ↔ IsEpisode e ∧ IsGrade g
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ e' g', encodeEpisode e' = e → gradeWord g' = g → out = (gradeWord (answer e' g'), 0)

/-- The reply of `attempt` to any words: code 2 with the word 0 for malformed episode words, and
otherwise code 0 with 1 exactly when the record observed the attempt. -/
structure AttemptRaw (e : EpisodeWords) (out : UInt64 × UInt64) : Prop where
  episode : out.2 = 2 ↔ ¬ IsEpisode e
  valid : out.2 = 0 ↔ IsEpisode e
  malformed : out.2 ≠ 0 → out.1 = 0
  source : ∀ e', encodeEpisode e' = e → out = (bit e'.after.attempted, 0)

theorem update_raw (s : Setup) (e : EpisodeWords) (x : ActWords) :
    UpdateRaw s e x (update s e x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro e' a ok rfl rfl
    exact update_values s (isSetup_iff.mp ok) e' a
  all_goals try simp only [isSetup_iff, isEpisode_iff, isAct_iff]
  all_goals unfold update
  all_goals cases setupOk s <;> cases episodeOk e <;> cases actOk x <;> simp

theorem track_raw (s : Setup) (q : QuestionWords) (x : ActWords) :
    TrackRaw s q x (track s q x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro r a ok rfl n rfl
    exact track_values s (isSetup_iff.mp ok) r n a
  all_goals try simp only [isSetup_iff, isQuestion_iff, isAct_iff]
  all_goals unfold track
  all_goals cases setupOk s <;> cases questionOk q <;> cases actOk x <;> simp

theorem assess_raw (e : EpisodeWords) (f : UInt64) : AssessRaw e f (assess e f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro e' f' rfl rfl
    exact assess_values e' f'
  all_goals try simp only [isEpisode_iff, isFinding_iff]
  all_goals unfold assess
  all_goals cases episodeOk e <;> cases findingOk f <;> simp

theorem standing_raw (q : QuestionWords) :
    QuestionRaw Question.standing q (questionStanding q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro r rfl n
    exact questionStanding_values r n
  all_goals try simp only [isQuestion_iff]
  all_goals unfold questionStanding
  all_goals cases questionOk q <;> simp

theorem progress_raw (q : QuestionWords) :
    QuestionRaw Question.progress q (questionProgress q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro r rfl n
    exact questionProgress_values r n
  all_goals try simp only [isQuestion_iff]
  all_goals unfold questionProgress
  all_goals cases questionOk q <;> simp

theorem combine_raw (g k : UInt64) : CombineRaw g k (combine g k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro g' k' rfl rfl
    exact combine_values g' k'
  all_goals try simp only [isGrade_iff]
  all_goals unfold combine
  all_goals cases gradeOk g <;> cases gradeOk k <;> simp

theorem assumption_raw (e : EpisodeWords) (g : UInt64) :
    AnswerRaw assumptionGrade e g (answerAssumption e g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro e' g' rfl rfl
    exact answerAssumption_values e' g'
  all_goals try simp only [isEpisode_iff, isGrade_iff]
  all_goals unfold answerAssumption
  all_goals cases episodeOk e <;> cases gradeOk g <;> simp

theorem relief_raw (e : EpisodeWords) (g : UInt64) :
    AnswerRaw reliefGrade e g (answerRelief e g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro e' g' rfl rfl
    exact answerRelief_values e' g'
  all_goals try simp only [isEpisode_iff, isGrade_iff]
  all_goals unfold answerRelief
  all_goals cases episodeOk e <;> cases gradeOk g <;> simp

theorem attempt_raw (e : EpisodeWords) : AttemptRaw e (attempt e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro e' rfl
    exact attempt_values e'
  all_goals try simp only [isEpisode_iff]
  all_goals unfold attempt
  all_goals cases episodeOk e <;> simp

/-- Arbitrary words: every call returns results that the `Raw` structures describe. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ s e x, ∃ out, Updated mod env store s e x out ∧ UpdateRaw s e x out) ∧
    (∀ s q x, ∃ out, Tracked mod env store s q x out ∧ TrackRaw s q x out) ∧
    (∀ e f, ∃ out, Assessed mod env store e f out ∧ AssessRaw e f out) ∧
    (∀ q, ∃ out, Standing mod env store q out ∧ QuestionRaw Question.standing q out) ∧
    (∀ q, ∃ out, Progressed mod env store q out ∧ QuestionRaw Question.progress q out) ∧
    (∀ g k, ∃ out, Combined mod env store g k out ∧ CombineRaw g k out) ∧
    (∀ e g, ∃ out, AnsweredAssumption mod env store e g out ∧ AnswerRaw assumptionGrade e g out) ∧
    (∀ e g, ∃ out, AnsweredRelief mod env store e g out ∧ AnswerRaw reliefGrade e g out) ∧
    ∀ e, ∃ out, Attempt mod env store e out ∧ AttemptRaw e out

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun s e x => ⟨_, updateCall env store s e x, update_raw s e x⟩,
    fun s q x => ⟨_, trackCall env store s q x, track_raw s q x⟩,
    fun e f => ⟨_, assessCall env store e f, assess_raw e f⟩,
    fun q => ⟨_, standingCall env store q, standing_raw q⟩,
    fun q => ⟨_, progressCall env store q, progress_raw q⟩,
    fun g k => ⟨_, combineCall env store g k, combine_raw g k⟩,
    fun e g => ⟨_, assumptionCall env store e g, assumption_raw e g⟩,
    fun e g => ⟨_, reliefCall env store e g, relief_raw e g⟩,
    fun e => ⟨_, attemptCall env store e, attempt_raw e⟩⟩

/-! ## The host's calls over a history -/

/-- The host's `combine` calls over the grade words `gs`, from the last to the first and starting
from the grade word 0: each call combines one word with the result of the calls on the words after
it, returns code 0, and `r` is the result of the first. -/
def Folds (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    List UInt64 → UInt64 → Prop
  | [], r => r = 0
  | g :: gs, r => ∃ r', Folds mod env store gs r' ∧ Combined mod env store g r' (r, 0)

open Classical in
/-- The queries after the history `h`, on the specification's words: `assess` returns the
specification's grade of every finding; `questionStanding` and `questionProgress` return the
grades of every roster question; the `combine` calls over the standing replies give the word of
the roster's grade, `rosterGrade`; `answerAssumption` and `answerRelief` with it return the words
of `assumptionGrade` and `reliefGrade` of the specification's record and that grade, which are
met exactly when `Endorsable` and `Completed` hold; and `attempt` returns 1 exactly when the
incoming specialist indicated assumption. -/
def Queries (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : Setup)
    (roster : List UInt64) (h : List Act) : Prop :=
  (∀ f, Assessed mod env store (encodeEpisode (Episode.of s h)) (findingWord f)
    (gradeWord (grade f (Episode.of s h)), 0)) ∧
  (∀ q ∈ roster,
    Standing mod env store (encodeQuestion (Question.of s q h))
      (gradeWord (Question.of s q h).standing, 0) ∧
    Progressed mod env store (encodeQuestion (Question.of s q h))
      (gradeWord (Question.of s q h).progress, 0)) ∧
  Folds mod env store (roster.map fun q => gradeWord (Question.of s q h).standing)
    (gradeWord (rosterGrade s roster h)) ∧
  AnsweredAssumption mod env store (encodeEpisode (Episode.of s h))
    (gradeWord (rosterGrade s roster h))
    (gradeWord (assumptionGrade (Episode.of s h) (rosterGrade s roster h)), 0) ∧
  (assumptionGrade (Episode.of s h) (rosterGrade s roster h) = .met ↔ Endorsable s roster h) ∧
  AnsweredRelief mod env store (encodeEpisode (Episode.of s h))
    (gradeWord (rosterGrade s roster h))
    (gradeWord (reliefGrade (Episode.of s h) (rosterGrade s roster h)), 0) ∧
  (reliefGrade (Episode.of s h) (rosterGrade s roster h) = .met ↔ Completed s roster h) ∧
  Attempt mod env store (encodeEpisode (Episode.of s h)) (bit (decide (Attempted s h)), 0)

/-- The calls for the acts `acts`, oldest first, after the history `h`: `update` on the
specification's episode words and `track` on the specification's words of each roster question,
each with the words of the act in canonical form, return code 0 and the specification's words
after the act, and the queries after the act are the specification's. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : Setup)
    (roster : List UInt64) : List Act → List Act → Prop
  | _, [] => True
  | h, a :: acts =>
    Updated mod env store s (encodeEpisode (Episode.of s h)) (encodeAct (normAct a))
      (encodeEpisode (Episode.of s (a :: h)), 0) ∧
    (∀ q ∈ roster, Tracked mod env store s (encodeQuestion (Question.of s q h))
      (encodeAct (normAct a)) (encodeQuestion (Question.of s q (a :: h)), 0)) ∧
    Queries mod env store s roster (a :: h) ∧ Calls mod env store s roster (a :: h) acts

theorem folds (env : HostEnv Unit) (store : Store Unit) :
    ∀ gs : List Grade,
      Folds compiled.module env store (gs.map gradeWord) (gradeWord (gs.foldr Grade.worse .met))
  | [] => rfl
  | g :: gs => by
    refine ⟨_, folds env store gs, ?_⟩
    have c := combineCall env store (gradeWord g) (gradeWord (gs.foldr Grade.worse .met))
    rwa [combine_values] at c

open Classical in
theorem queries (env : HostEnv Unit) (store : Store Unit) (s : Setup) (roster : List UInt64)
    (pos : ∀ q ∈ roster, q ≠ 0) (h : List Act) :
    Queries compiled.module env store s roster h := by
  have a := assumption_met s roster h
  have r := relief_met s roster h
  unfold assumption at a
  unfold relief at r
  rw [run_eq, questionsGrade_eq] at a r
  refine ⟨fun f => ?_, fun q mem => ⟨?_, ?_⟩, ?_, ?_, a, ?_, r, ?_⟩
  · have u := assessCall env store (encodeEpisode (Episode.of s h)) (findingWord f)
    rwa [assess_values] at u
  · have u := standingCall env store (encodeQuestion (Question.of s q h))
    rwa [questionStanding_values _ (pos q mem)] at u
  · have u := progressCall env store (encodeQuestion (Question.of s q h))
    rwa [questionProgress_values _ (pos q mem)] at u
  · have := folds env store (roster.map fun q => (Question.of s q h).standing)
    rw [List.map_map, List.foldr_map] at this
    exact this
  · have u := assumptionCall env store (encodeEpisode (Episode.of s h))
      (gradeWord (rosterGrade s roster h))
    rwa [answerAssumption_values] at u
  · have u := reliefCall env store (encodeEpisode (Episode.of s h))
      (gradeWord (rosterGrade s roster h))
    rwa [answerRelief_values] at u
  · have u := attemptCall env store (encodeEpisode (Episode.of s h))
    rwa [attempt_values] at u

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (s : Setup) (ok : setupOk s = true)
    (roster : List UInt64) (pos : ∀ q ∈ roster, q ≠ 0) :
    ∀ h acts : List Act, Calls compiled.module env store s roster h acts
  | _, [] => trivial
  | h, a :: acts => by
    refine ⟨?_, fun q mem => ?_, queries env store s roster pos (a :: h),
      calls_from env store s ok roster pos (a :: h) acts⟩
    · have u := updateCall env store s (encodeEpisode (Episode.of s h)) (encodeAct (normAct a))
      rwa [update_values s ok, advance_of] at u
    · have n : (Question.of s q h).id ≠ 0 := pos q mem
      have u := trackCall env store s (encodeQuestion (Question.of s q h)) (encodeAct (normAct a))
      rwa [track_values s ok _ n, advanceQuestion_of] at u

/-- For every valid setup, every roster of positive identities, and every history, oldest first,
the host's calls from the words of the blank records return code 0 and the specification's words
after every act, and the queries give the specification's grades and answers before the first
act and after every act. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (s : Setup) (roster : List UInt64)
    (acts : List Act), IsSetup s → (∀ q ∈ roster, q ≠ 0) →
    encodeEpisode Episode.blank = encodeEpisode (Episode.of s []) ∧
    (∀ q, encodeQuestion (Question.blank q) = encodeQuestion (Question.of s q [])) ∧
    Queries mod env store s roster [] ∧ Calls mod env store s roster [] acts

theorem series : Series compiled.module := fun env store s roster acts ok pos => by
  refine ⟨?_, fun q => ?_, queries env store s roster pos [],
    calls_from env store s (isSetup_iff.mp ok) roster pos [] acts⟩
  · rw [← run_eq]
    rfl
  · rw [← Question.run_eq]
    rfl

/-! ## Literal words -/

open Cases in
/-- The host's episode words after the complete relief of `Demos.ATC.Relief.Cases.full`, and the
replies of the queries on them with the roster's grade word 0. -/
theorem complete_words :
    (runWords crew (after full)).list =
      [1, 0, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
        1, 1, 1405, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    answerAssumption (runWords crew (after full)) 0 = (0, 0) ∧
    answerRelief (runWords crew (after full)) 0 = (0, 0) ∧
    attempt (runWords crew (after full)) = (1, 0) := by
  decide +kernel

open Cases in
/-- After the premature assumption of `Demos.ATC.Relief.Cases.openQuestion`, question 2's words
show it asked at the attempt, its standing is failed, the fold of the roster is failed, the answer
for assumption is failed, and the attempt is observed. -/
theorem premature_words :
    (questionWords crew 2 (after (openQuestion ++ [inc .assume]))).list = [2, 1, 0, 1, 1, 0] ∧
    questionStanding (questionWords crew 2 (after (openQuestion ++ [inc .assume]))) = (1, 0) ∧
    combineAll (roster.map fun q =>
      (questionStanding (questionWords crew q (after (openQuestion ++ [inc .assume])))).1) = 1 ∧
    answerAssumption (runWords crew (after (openQuestion ++ [inc .assume]))) 1 = (1, 0) ∧
    attempt (runWords crew (after (openQuestion ++ [inc .assume]))) = (1, 0) := by
  decide +kernel

open Cases in
/-- The compiled `answerRelief` call on the host's words after the complete relief returns the
grade word 0 with code 0. -/
theorem complete_run (env : HostEnv Unit) (store : Store Unit) :
    AnsweredRelief compiled.module env store (runWords crew (after full)) 0 (0, 0) := by
  have u := reliefCall env store (runWords crew (after full)) 0
  rwa [complete_words.2.2.1] at u

#print axioms updateCall
#print axioms trackCall
#print axioms interface
#print axioms behavior
#print axioms series
#print axioms complete_words
#print axioms premature_words
#print axioms complete_run
#print axioms run_eq
#print axioms Question.run_eq
#print axioms assumption_met
#print axioms relief_met
#print axioms endorsable_before
#print axioms endorsed_order
#print axioms completed_order
#print axioms run_assumption_kept
#print axioms assumption_kept
#print axioms assumption_eq
#print axioms relief_eq
#print axioms stage_other
#print axioms stage_ask
#print axioms second_attempt
#print axioms release_first
#print axioms misattributed
#print axioms advance_irregular
#print axioms irregular_no_step
#print axioms attempted_iff
#print axioms questionsGrade_eq
#print axioms runWords_spec
#print axioms questionWords_spec
#print axioms roster_words
#print axioms folds
#print axioms queries
#print axioms calls_from
#print axioms Cases.complete_relief
#print axioms Cases.complete_conditions
#print axioms Cases.ready_to_assume
#print axioms Cases.open_question
#print axioms Cases.premature_then_late_answer
#print axioms Cases.reask
#print axioms Cases.question_out_of_order
#print axioms Cases.question_zero
#print axioms Cases.repeated_ask
#print axioms Cases.incomplete_traffic
#print axioms Cases.vehicle_not_covered
#print axioms Cases.alternate_status_review
#print axioms Cases.early_ready
#print axioms Cases.reversed_release
#print axioms Cases.duplicate_assumption
#print axioms Cases.duplicate_sign_off
#print axioms Cases.wrong_actor
#print axioms Cases.conditional_assistance
#print axioms Cases.asde_late_or_absent
#print axioms Cases.asde_first_decides
#print axioms Cases.sign_on_time
#print axioms Cases.outgoing_signs
#print axioms Cases.briefing_questions
#print axioms Completed.outgoing_entry
#print axioms Cases.nothing_supplied

end Demos.ATC.Relief
