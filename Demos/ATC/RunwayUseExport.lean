module

public import Demos.ATC.RunwayUseVerified
public import Demos.ATC.RunwayUseCases
public import Verified.Call

@[expose] public section

/-! The calls of `atcRunwayUse.wasm`.  `Interface` states the module's validity, exports, indices,
types, and initial store, and `Behavior` the reply of every export to arbitrary words by the
reply relations of `Demos/ATC/RunwayUseSpec.lean`.  The module keeps no state between calls, and a
call records nothing.  Each export answers one provision's question about the words that the
host passes, and a reply of 1 authorizes no movement. -/

namespace Demos.ATC.RunwayUse

open Wasm LeanExe.Pipeline

/-- Every run of the function at `index` on the argument words `args` returns the word `out` and
keeps the store. -/
def Replies (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (index : Nat)
    (args : List UInt64) (out : UInt64) : Prop :=
  Runs false env mod index store (args.map Value.i64).reverse fun final vs =>
    final = store ∧ vs = [.i64 out]

local macro "pure_call" h:term : tactic => `(tactic| (
  refine ($h).mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl))

theorem combinationCall (env : HostEnv Unit) (store : Store Unit) (k e d : UInt64) :
    Replies compiled.module env store 26 [k, e, d] (combination k e d) := by
  pure_call compiled.combination.pure env store (k, e, d)

theorem supervisionCall (env : HostEnv Unit) (store : Store Unit) (s c : UInt64) :
    Replies compiled.module env store 27 [s, c] (supervision s c) := by
  pure_call compiled.supervision.pure env store (s, c)

theorem simultaneousCall (env : HostEnv Unit) (store : Store Unit) (n t a m : UInt64) :
    Replies compiled.module env store 28 [n, t, a, m] (simultaneous n t a m) := by
  pure_call compiled.simultaneous.pure env store (n, t, a, m)

theorem basisCall (env : HostEnv Unit) (store : Store Unit) (n v p a s : UInt64) :
    Replies compiled.module env store 29 [n, v, p, a, s] (basis n v p a s) := by
  pure_call compiled.basis.pure env store (n, v, p, a, s)

theorem landingCall (env : HostEnv Unit) (store : Store Unit) (p a c v : UInt64) :
    Replies compiled.module env store 30 [p, a, c, v] (landing p a c v) := by
  pure_call compiled.landing.pure env store (p, a, c, v)

theorem directiveItemCall (env : HostEnv Unit) (store : Store Unit) (x a i : UInt64) :
    Replies compiled.module env store 31 [x, a, i] (directiveItem x a i) := by
  pure_call compiled.directiveItem.pure env store (x, a, i)

theorem osReviewCall (env : HostEnv Unit) (store : Store Unit) (v a d : UInt64) :
    Replies compiled.module env store 32 [v, a, d] (osReview v a d) := by
  pure_call compiled.osReview.pure env store (v, a, d)

theorem nightIntersectionCall (env : HostEnv Unit) (store : Store Unit) (i n o a : UInt64) :
    Replies compiled.module env store 33 [i, n, o, a] (nightIntersection i n o a) := by
  pure_call compiled.nightIntersection.pure env store (i, n, o, a)

theorem dailyEntryCall (env : HostEnv Unit) (store : Store Unit) (c e : UInt64) :
    Replies compiled.module env store 34 [c, e] (dailyEntry c e) := by
  pure_call compiled.dailyEntry.pure env store (c, e)

theorem submissionCall (env : HostEnv Unit) (store : Store Unit) (s p d i : UInt64) :
    Replies compiled.module env store 35 [s, p, d, i] (submission s p d i) := by
  pure_call compiled.submission.pure env store (s, p, d, i)

theorem changeNoticeCall (env : HostEnv Unit) (store : Store Unit) (p n : UInt64) :
    Replies compiled.module env store 36 [p, n] (changeNotice p n) := by
  pure_call compiled.changeNotice.pure env store (p, n)

theorem approvalCall (env : HostEnv Unit) (store : Store Unit) (n d p a t : UInt64) :
    Replies compiled.module env store 37 [n, d, p, a, t] (approval n d p a t) := by
  pure_call compiled.approval.pure env store (n, d, p, a, t)

theorem annualReviewCall (env : HostEnv Unit) (store : Store Unit) (d v f a : UInt64) :
    Replies compiled.module env store 38 [d, v, f, a] (annualReview d v f a) := by
  pure_call compiled.annualReview.pure env store (d, v, f, a)

theorem runwayDirectiveCall (env : HostEnv Unit) (store : Store Unit) (e c l g : UInt64) :
    Replies compiled.module env store 39 [e, c, l, g] (runwayDirective e c l g) := by
  pure_call compiled.runwayDirective.pure env store (e, c, l, g)

theorem authorizationCall (env : HostEnv Unit) (store : Store Unit) (x d f c s : UInt64) :
    Replies compiled.module env store 40 [x, d, f, c, s] (authorization x d f c s) := by
  pure_call compiled.authorization.pure env store (x, d, f, c, s)

theorem memoryAidCall (env : HostEnv Unit) (store : Store Unit) (k p t d s w : UInt64) :
    Replies compiled.module env store 41 [k, p, t, d, s, w] (memoryAid k p t d s w) := by
  pure_call compiled.memoryAid.pure env store (k, p, t, d, s, w)

theorem exceptionCall (env : HostEnv Unit) (store : Store Unit) (a q c n d v : UInt64) :
    Replies compiled.module env store 42 [a, q, c, n, d, v] (exception a q c n d v) := by
  pure_call compiled.exception.pure env store (a, q, c, n, d, v)

theorem coordinatorCall (env : HostEnv Unit) (store : Store Unit) (t f c k d a o : UInt64) :
    Replies compiled.module env store 43 [t, f, c, k, d, a, o] (coordinator t f c k d a o) := by
  pure_call compiled.coordinator.pure env store (t, f, c, k, d, a, o)

theorem performanceCall (env : HostEnv Unit) (store : Store Unit) (t n p : UInt64) :
    Replies compiled.module env store 44 [t, n, p] (performance t n p) := by
  pure_call compiled.performance.pure env store (t, n, p)

theorem diagramsCall (env : HostEnv Unit) (store : Store Unit) (i d g c : UInt64) :
    Replies compiled.module env store 45 [i, d, g, c] (diagrams i d g c) := by
  pure_call compiled.diagrams.pure env store (i, d, g, c)

theorem exitDirectiveCall (env : HostEnv Unit) (store : Store Unit) (b d : UInt64) :
    Replies compiled.module env store 46 [b, d] (exitDirective b d) := by
  pure_call compiled.exitDirective.pure env store (b, d)

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "combination", 26), (0, "supervision", 27),
    (0, "simultaneous", 28), (0, "basis", 29), (0, "landing", 30), (0, "directiveItem", 31),
    (0, "osReview", 32), (0, "nightIntersection", 33), (0, "dailyEntry", 34),
    (0, "submission", 35), (0, "changeNotice", 36), (0, "approval", 37),
    (0, "annualReview", 38), (0, "runwayDirective", 39), (0, "authorization", 40),
    (0, "memoryAid", 41), (0, "exception", 42), (0, "coordinator", 43),
    (0, "performance", 44), (0, "diagrams", 45), (0, "exitDirective", 46),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

/-- Each export's name, function index, and number of word arguments. -/
def exportTable : List (String × Nat × Nat) :=
  [("combination", 26, 3), ("supervision", 27, 2), ("simultaneous", 28, 4), ("basis", 29, 5),
    ("landing", 30, 4), ("directiveItem", 31, 3), ("osReview", 32, 3),
    ("nightIntersection", 33, 4), ("dailyEntry", 34, 2), ("submission", 35, 4),
    ("changeNotice", 36, 2), ("approval", 37, 5), ("annualReview", 38, 4),
    ("runwayDirective", 39, 4), ("authorization", 40, 5), ("memoryAid", 41, 6),
    ("exception", 42, 6), ("coordinator", 43, 7), ("performance", 44, 3), ("diagrams", 45, 4),
    ("exitDirective", 46, 2)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.imports = [] ∧
    (∀ x ∈ exportTable, mod.findExport x.1 = some x.2.1 ∧
      (Wasm.Encoding.Spec.Validity.functionTypes mod)[x.2.1]? =
        some ⟨List.replicate x.2.2 .i64, [.i64]⟩) ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-- Arbitrary words: every export's reply is the one that its reply relation states. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ k e d, ∃ r, Replies mod env store 26 [k, e, d] r ∧ CombinationReply k e d r) ∧
    (∀ s c, ∃ r, Replies mod env store 27 [s, c] r ∧ SupervisionReply s c r) ∧
    (∀ n t a m, ∃ r, Replies mod env store 28 [n, t, a, m] r ∧ SimultaneousReply n t a m r) ∧
    (∀ n v p a s, ∃ r, Replies mod env store 29 [n, v, p, a, s] r ∧ BasisReply n v p a s r) ∧
    (∀ p a c v, ∃ r, Replies mod env store 30 [p, a, c, v] r ∧ LandingReply p a c v r) ∧
    (∀ x a i, ∃ r, Replies mod env store 31 [x, a, i] r ∧ ItemReply x a i r) ∧
    (∀ v a d, ∃ r, Replies mod env store 32 [v, a, d] r ∧ ReviewReply v a d r) ∧
    (∀ i n o a, ∃ r, Replies mod env store 33 [i, n, o, a] r ∧ NightReply i n o a r) ∧
    (∀ c e, ∃ r, Replies mod env store 34 [c, e] r ∧ EntryReply c e r) ∧
    (∀ s p d i, ∃ r, Replies mod env store 35 [s, p, d, i] r ∧ SubmissionReply s p d i r) ∧
    (∀ p n, ∃ r, Replies mod env store 36 [p, n] r ∧ ChangeReply p n r) ∧
    (∀ n d p a t, ∃ r, Replies mod env store 37 [n, d, p, a, t] r ∧ ApprovalReply n d p a t r) ∧
    (∀ d v f a, ∃ r, Replies mod env store 38 [d, v, f, a] r ∧ AnnualReply d v f a r) ∧
    (∀ e c l g, ∃ r, Replies mod env store 39 [e, c, l, g] r ∧ DirectiveReply e c l g r) ∧
    (∀ x d f c s, ∃ r, Replies mod env store 40 [x, d, f, c, s] r ∧
      AuthorizationReply x d f c s r) ∧
    (∀ k p t d s w, ∃ r, Replies mod env store 41 [k, p, t, d, s, w] r ∧
      AidReply k p t d s w r) ∧
    (∀ a q c n d v, ∃ r, Replies mod env store 42 [a, q, c, n, d, v] r ∧
      ExceptionReply a q c n d v r) ∧
    (∀ t f c k d a o, ∃ r, Replies mod env store 43 [t, f, c, k, d, a, o] r ∧
      CoordinatorReply t f c k d a o r) ∧
    (∀ t n p, ∃ r, Replies mod env store 44 [t, n, p] r ∧ PerformanceReply t n p r) ∧
    (∀ i d g c, ∃ r, Replies mod env store 45 [i, d, g, c] r ∧ DiagramReply i d g c r) ∧
    ∀ b d, ∃ r, Replies mod env store 46 [b, d] r ∧ ExitReply b d r

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun k e d => ⟨_, combinationCall env store k e d, combination_exact k e d⟩,
    fun s c => ⟨_, supervisionCall env store s c, supervision_exact s c⟩,
    fun n t a m => ⟨_, simultaneousCall env store n t a m, simultaneous_exact n t a m⟩,
    fun n v p a s => ⟨_, basisCall env store n v p a s, basis_exact n v p a s⟩,
    fun p a c v => ⟨_, landingCall env store p a c v, landing_exact p a c v⟩,
    fun x a i => ⟨_, directiveItemCall env store x a i, directiveItem_exact x a i⟩,
    fun v a d => ⟨_, osReviewCall env store v a d, osReview_exact v a d⟩,
    fun i n o a => ⟨_, nightIntersectionCall env store i n o a, nightIntersection_exact i n o a⟩,
    fun c e => ⟨_, dailyEntryCall env store c e, dailyEntry_exact c e⟩,
    fun s p d i => ⟨_, submissionCall env store s p d i, submission_exact s p d i⟩,
    fun p n => ⟨_, changeNoticeCall env store p n, changeNotice_exact p n⟩,
    fun n d p a t => ⟨_, approvalCall env store n d p a t, approval_exact n d p a t⟩,
    fun d v f a => ⟨_, annualReviewCall env store d v f a, annualReview_exact d v f a⟩,
    fun e c l g => ⟨_, runwayDirectiveCall env store e c l g, runwayDirective_exact e c l g⟩,
    fun x d f c s => ⟨_, authorizationCall env store x d f c s, authorization_exact x d f c s⟩,
    fun k p t d s w => ⟨_, memoryAidCall env store k p t d s w, memoryAid_exact k p t d s w⟩,
    fun a q c n d v => ⟨_, exceptionCall env store a q c n d v, exception_exact a q c n d v⟩,
    fun t f c k d a o =>
      ⟨_, coordinatorCall env store t f c k d a o, coordinator_exact t f c k d a o⟩,
    fun t n p => ⟨_, performanceCall env store t n p, performance_exact t n p⟩,
    fun i d g c => ⟨_, diagramsCall env store i d g c, diagrams_exact i d g c⟩,
    fun b d => ⟨_, exitDirectiveCall env store b d, exitDirective_exact b d⟩⟩

#print axioms interface
#print axioms behavior
#print axioms combination_exact
#print axioms supervision_exact
#print axioms simultaneous_exact
#print axioms basis_exact
#print axioms landing_exact
#print axioms directiveItem_exact
#print axioms osReview_exact
#print axioms nightIntersection_exact
#print axioms dailyEntry_exact
#print axioms submission_exact
#print axioms changeNotice_exact
#print axioms approval_exact
#print axioms annualReview_exact
#print axioms runwayDirective_exact
#print axioms authorization_exact
#print axioms memoryAid_exact
#print axioms exception_exact
#print axioms coordinator_exact
#print axioms performance_exact
#print axioms diagrams_exact
#print axioms exitDirective_exact
#print axioms Cases.positions
#print axioms Cases.assisted
#print axioms Cases.directive
#print axioms Cases.nightOperation
#print axioms Cases.authorizations
#print axioms Cases.aidsAndCoordinators
#print axioms Cases.reviews

end Demos.ATC.RunwayUse
