module

public import Demos.ATC.TakeoffWeatherVerified
public import Demos.ATC.TakeoffWeatherProof
public import Verified.Call

@[expose] public section

/-! Calls of the compiled takeoff weather tests, `atcTakeoffWeather.wasm`.

| Export | Entry | Arguments | Results |
|---|---|---|---|
| `scope` | 5 | selector, part, IFR, civil | applies |
| `minima` | 6 | prescribed, meets, authorized, helicopter, engines, visibility | met |
| `departure` | 7 | published, uses, assigned | met |
| `obstacle` | 8 | part, procedure, subpart I, home State, assigned | met |
| `conversion` | 9 | prescribed, reported, Category II | applies |
| `rvrRow` | 11 | runway visual range | status, visibility |
| `visibility` | 12 | runway visual range, measured visibility | met |
| `weather121` | 13 | specified, meets specifications, meets parts, cleared | met |
| `weather125` | 14 | meets specifications, cleared | met |
| `source` | 15 | source | approved |
| `straightIn` | 16 | authorized, at or above, unrestricted, wind, facilities, approved | met |
| `takeoff135` | 17 | prescribed, meets selected, and the six facts of `straightIn` | met |

Every export keeps the store and returns its Lean function's value on every word (`Interface`).
`Behavior` states the answers on arbitrary words: 0 when some word is malformed, and otherwise 1
exactly when the provision's predicate holds of the decoded facts and 2 exactly when it fails.
`rvrRow` and `visibility` read any word, and answer status 6 exactly for a runway visual range
without a row of the table.  The weather condition of 121.651(a) holds when `weather121` and
`source` both answer 1, and that of 135.225 when `takeoff135` and `source` both answer 1. -/

namespace Demos.ATC.TakeoffWeather.Words

open Wasm LeanExe.Pipeline Demos.ATC.TakeoffWeather

/-- Every run of entry `entry` with the arguments `args` keeps the store and returns `out`. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (entry : Nat)
    (args out : List UInt64) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (out.map Value.i64).reverse

/-- Every run of entry `entry` keeps the store and returns the words of a value that meets `P`. -/
def Answers {α : Type} (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (entry : Nat) (args : List UInt64) (words : α → List UInt64) (P : α → Prop) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ out, vs = ((words out).map Value.i64).reverse ∧ P out

theorem answers_of {α : Type} {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit}
    {entry : Nat} {args : List UInt64} {words : α → List UInt64} {out : α} {P : α → Prop}
    (ran : Returned mod env store entry args (words out)) (hp : P out) :
    Answers mod env store entry args words P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, out, hv, hp⟩

def One.words (o : UInt64) : List UInt64 := [o]
def Two.words (o : UInt64 × UInt64) : List UInt64 := [o.1, o.2]

theorem scope_call (env : HostEnv Unit) (store : Store Unit) (sel part ifr civil : UInt64) :
    Returned compiled.module env store 5 [sel, part, ifr, civil]
      (One.words (scope sel part ifr civil)) := by
  have h := compiled.scope.pure env store (sel, part, ifr, civil)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem minima_call (env : HostEnv Unit) (store : Store Unit)
    (prescribed meets authorized helicopter engines visibility : UInt64) :
    Returned compiled.module env store 6
      [prescribed, meets, authorized, helicopter, engines, visibility]
      (One.words (minima prescribed meets authorized helicopter engines visibility)) := by
  have h := compiled.minima.pure env store
    (prescribed, meets, authorized, helicopter, engines, visibility)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem departure_call (env : HostEnv Unit) (store : Store Unit)
    (published uses assigned : UInt64) :
    Returned compiled.module env store 7 [published, uses, assigned]
      (One.words (departure published uses assigned)) := by
  have h := compiled.departure.pure env store (published, uses, assigned)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem obstacle_call (env : HostEnv Unit) (store : Store Unit)
    (part procedure subpartI homeState assigned : UInt64) :
    Returned compiled.module env store 8 [part, procedure, subpartI, homeState, assigned]
      (One.words (obstacle part procedure subpartI homeState assigned)) := by
  have h := compiled.obstacle.pure env store (part, procedure, subpartI, homeState, assigned)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem conversion_call (env : HostEnv Unit) (store : Store Unit)
    (prescribed reported categoryII : UInt64) :
    Returned compiled.module env store 9 [prescribed, reported, categoryII]
      (One.words (conversion prescribed reported categoryII)) := by
  have h := compiled.conversion.pure env store (prescribed, reported, categoryII)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem rvrRow_call (env : HostEnv Unit) (store : Store Unit) (rvr : UInt64) :
    Returned compiled.module env store 11 [rvr] (Two.words (rvrRow rvr)) := by
  have h := compiled.rvrRow.pure env store rvr
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem visibility_call (env : HostEnv Unit) (store : Store Unit) (rvr measured : UInt64) :
    Returned compiled.module env store 12 [rvr, measured]
      (One.words (visibility rvr measured)) := by
  have h := compiled.visibility.pure env store (rvr, measured)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem weather121_call (env : HostEnv Unit) (store : Store Unit)
    (specified meetsSpecs meetsParts cleared : UInt64) :
    Returned compiled.module env store 13 [specified, meetsSpecs, meetsParts, cleared]
      (One.words (weather121 specified meetsSpecs meetsParts cleared)) := by
  have h := compiled.weather121.pure env store (specified, meetsSpecs, meetsParts, cleared)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem weather125_call (env : HostEnv Unit) (store : Store Unit) (meetsSpecs cleared : UInt64) :
    Returned compiled.module env store 14 [meetsSpecs, cleared]
      (One.words (weather125 meetsSpecs cleared)) := by
  have h := compiled.weather125.pure env store (meetsSpecs, cleared)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem source_call (env : HostEnv Unit) (store : Store Unit) (s : UInt64) :
    Returned compiled.module env store 15 [s] (One.words (source s)) := by
  have h := compiled.source.pure env store s
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem straightIn_call (env : HostEnv Unit) (store : Store Unit) (a b c d e f : UInt64) :
    Returned compiled.module env store 16 [a, b, c, d, e, f]
      (One.words (straightIn a b c d e f)) := by
  have h := compiled.straightIn.pure env store (a, b, c, d, e, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem takeoff135_call (env : HostEnv Unit) (store : Store Unit) (p m a b c d e f : UInt64) :
    Returned compiled.module env store 17 [p, m, a, b, c, d, e, f]
      (One.words (takeoff135 p m a b c d e f)) := by
  have h := compiled.takeoff135.pure env store (p, m, a, b, c, d, e, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Arbitrary words.  A test answers 0 when some word is malformed, and otherwise 1 exactly when
the provision's predicate holds of the decoded facts and 2 exactly when it fails.  The runway
visual range table answers status 1 and the visibility exactly for the pairs of the table, and
status 6 and 0 otherwise. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ sel part ifr civil, Answers mod env store 5 [sel, part, ifr, civil] One.words fun out =>
      (¬((sel = 1 ∨ sel = 2) ∧ PartWord part ∧ ifr ≤ 1 ∧ civil ≤ 1) → out = 0) ∧
      ((sel = 1 ∨ sel = 2) ∧ PartWord part ∧ ifr ≤ 1 ∧ civil ≤ 1 →
        (sel = 1 → (out = 1 ↔ Scope (partOf part) (ifr = 1) (civil = 1)) ∧
          (out = 2 ↔ ¬Scope (partOf part) (ifr = 1) (civil = 1))) ∧
        (sel = 2 → (out = 1 ↔ Scope4 (partOf part) (ifr = 1) (civil = 1)) ∧
          (out = 2 ↔ ¬Scope4 (partOf part) (ifr = 1) (civil = 1))))) ∧
    (∀ prescribed meets authorized helicopter engines visibility,
      Answers mod env store 6 [prescribed, meets, authorized, helicopter, engines, visibility]
        One.words fun out =>
        (¬(prescribed ≤ 1 ∧ meets ≤ 1 ∧ authorized ≤ 1 ∧ helicopter ≤ 1) → out = 0) ∧
        (prescribed ≤ 1 ∧ meets ≤ 1 ∧ authorized ≤ 1 ∧ helicopter ≤ 1 →
          (out = 1 ↔ Minima (prescribed = 1) (meets = 1) (authorized = 1) (helicopter = 1)
            engines.toNat visibility.toNat) ∧
          (out = 2 ↔ ¬Minima (prescribed = 1) (meets = 1) (authorized = 1) (helicopter = 1)
            engines.toNat visibility.toNat))) ∧
    (∀ published uses assigned, Answers mod env store 7 [published, uses, assigned] One.words
      fun out =>
        (¬(published ≤ 1 ∧ uses ≤ 1 ∧ assigned ≤ 1) → out = 0) ∧
        (published ≤ 1 ∧ uses ≤ 1 ∧ assigned ≤ 1 →
          (out = 1 ↔ Departure (published = 1) (uses = 1) (assigned = 1)) ∧
          (out = 2 ↔ ¬Departure (published = 1) (uses = 1) (assigned = 1)))) ∧
    (∀ part procedure subpartI homeState assigned,
      Answers mod env store 8 [part, procedure, subpartI, homeState, assigned] One.words
        fun out =>
        (¬(Part4Word part ∧ procedure ≤ 1 ∧ subpartI ≤ 1 ∧ homeState ≤ 1 ∧ assigned ≤ 1) →
          out = 0) ∧
        (Part4Word part ∧ procedure ≤ 1 ∧ subpartI ≤ 1 ∧ homeState ≤ 1 ∧ assigned ≤ 1 →
          (out = 1 ↔ Obstacle (part4Of part) (procedure = 1) (subpartI = 1) (homeState = 1)
            (assigned = 1)) ∧
          (out = 2 ↔ ¬Obstacle (part4Of part) (procedure = 1) (subpartI = 1) (homeState = 1)
            (assigned = 1)))) ∧
    (∀ prescribed reported categoryII,
      Answers mod env store 9 [prescribed, reported, categoryII] One.words fun out =>
        (¬(prescribed ≤ 1 ∧ reported ≤ 1 ∧ categoryII ≤ 1) → out = 0) ∧
        (prescribed ≤ 1 ∧ reported ≤ 1 ∧ categoryII ≤ 1 →
          (out = 1 ↔ Conversion (prescribed = 1) (reported = 1) (categoryII = 1)) ∧
          (out = 2 ↔ ¬Conversion (prescribed = 1) (reported = 1) (categoryII = 1)))) ∧
    (∀ rvr, Answers mod env store 11 [rvr] Two.words fun out =>
      (out.1 = 1 ↔ HasRow rvr.toNat) ∧ (out.1 = 6 ↔ ¬HasRow rvr.toNat) ∧
        (¬HasRow rvr.toNat → out.2 = 0) ∧
        ∀ v : Nat, (out.1 = 1 ∧ out.2.toNat = v) ↔ RvrRow rvr.toNat v) ∧
    (∀ rvr measured, Answers mod env store 12 [rvr, measured] One.words fun out =>
      (out = 6 ↔ ¬HasRow rvr.toNat) ∧ (out = 1 ↔ VisibilityMeets rvr.toNat measured.toNat) ∧
        (out = 2 ↔ HasRow rvr.toNat ∧ ¬VisibilityMeets rvr.toNat measured.toNat)) ∧
    (∀ specified meetsSpecs meetsParts cleared,
      Answers mod env store 13 [specified, meetsSpecs, meetsParts, cleared] One.words fun out =>
        (¬(specified ≤ 1 ∧ meetsSpecs ≤ 1 ∧ meetsParts ≤ 1 ∧ cleared ≤ 1) → out = 0) ∧
        (specified ≤ 1 ∧ meetsSpecs ≤ 1 ∧ meetsParts ≤ 1 ∧ cleared ≤ 1 →
          (out = 1 ↔ Weather121 (specified = 1) (meetsSpecs = 1) (meetsParts = 1) (cleared = 1)) ∧
          (out = 2 ↔
            ¬Weather121 (specified = 1) (meetsSpecs = 1) (meetsParts = 1) (cleared = 1)))) ∧
    (∀ meetsSpecs cleared, Answers mod env store 14 [meetsSpecs, cleared] One.words fun out =>
      (¬(meetsSpecs ≤ 1 ∧ cleared ≤ 1) → out = 0) ∧
      (meetsSpecs ≤ 1 ∧ cleared ≤ 1 →
        (out = 1 ↔ Weather125 (meetsSpecs = 1) (cleared = 1)) ∧
        (out = 2 ↔ ¬Weather125 (meetsSpecs = 1) (cleared = 1)))) ∧
    (∀ s, Answers mod env store 15 [s] One.words fun out =>
      (¬(1 ≤ s ∧ s ≤ 4) → out = 0) ∧
      (1 ≤ s ∧ s ≤ 4 → (out = 1 ↔ Approved (sourceOf s)) ∧ (out = 2 ↔ ¬Approved (sourceOf s)))) ∧
    (∀ a b c d e f, Answers mod env store 16 [a, b, c, d, e, f] One.words fun out =>
      (¬(a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) → out = 0) ∧
      (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 →
        (out = 1 ↔ StraightIn (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)) ∧
        (out = 2 ↔ ¬StraightIn (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)))) ∧
    (∀ p m a b c d e f, Answers mod env store 17 [p, m, a, b, c, d, e, f] One.words fun out =>
      (¬(p ≤ 1 ∧ m ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) → out = 0) ∧
      (p ≤ 1 ∧ m ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 →
        (out = 1 ↔ Takeoff135 (p = 1) (m = 1) (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1)) ∧
        (out = 2 ↔ ¬Takeoff135 (p = 1) (m = 1) (a = 1) (b = 1) (c = 1) (d = 1) (e = 1) (f = 1))))

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun sel part ifr civil =>
    answers_of (scope_call env store sel part ifr civil) (scope_spec sel part ifr civil),
  fun prescribed meets authorized helicopter engines visibility =>
    answers_of (minima_call env store prescribed meets authorized helicopter engines visibility)
      (minima_spec prescribed meets authorized helicopter engines visibility),
  fun published uses assigned =>
    answers_of (departure_call env store published uses assigned)
      (departure_spec published uses assigned),
  fun part procedure subpartI homeState assigned =>
    answers_of (obstacle_call env store part procedure subpartI homeState assigned)
      (obstacle_spec part procedure subpartI homeState assigned),
  fun prescribed reported categoryII =>
    answers_of (conversion_call env store prescribed reported categoryII)
      (conversion_spec prescribed reported categoryII),
  fun rvr => answers_of (rvrRow_call env store rvr) (rvrRow_spec rvr),
  fun rvr measured =>
    answers_of (visibility_call env store rvr measured) (visibility_spec rvr measured),
  fun specified meetsSpecs meetsParts cleared =>
    answers_of (weather121_call env store specified meetsSpecs meetsParts cleared)
      (weather121_spec specified meetsSpecs meetsParts cleared),
  fun meetsSpecs cleared =>
    answers_of (weather125_call env store meetsSpecs cleared) (weather125_spec meetsSpecs cleared),
  fun s => answers_of (source_call env store s) (source_spec s),
  fun a b c d e f =>
    answers_of (straightIn_call env store a b c d e f) (straightIn_spec a b c d e f),
  fun p m a b c d e f =>
    answers_of (takeoff135_call env store p m a b c d e f) (takeoff135_spec p m a b c d e f)⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "scope", 5), (0, "minima", 6), (0, "departure", 7),
    (0, "obstacle", 8), (0, "conversion", 9), (0, "rvrRow", 11), (0, "visibility", 12),
    (0, "weather121", 13), (0, "weather125", 14), (0, "source", 15), (0, "straightIn", 16),
    (0, "takeoff135", 17), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "scope" = some 5 ∧ mod.findExport "minima" = some 6 ∧
    mod.findExport "departure" = some 7 ∧ mod.findExport "obstacle" = some 8 ∧
    mod.findExport "conversion" = some 9 ∧ mod.findExport "rvrRow" = some 11 ∧
    mod.findExport "visibility" = some 12 ∧ mod.findExport "weather121" = some 13 ∧
    mod.findExport "weather125" = some 14 ∧ mod.findExport "source" = some 15 ∧
    mod.findExport "straightIn" = some 16 ∧ mod.findExport "takeoff135" = some 17 ∧
    mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 1 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store sel part ifr civil, Returned mod env store 5 [sel, part, ifr, civil]
      (One.words (scope sel part ifr civil))) ∧
    (∀ env store prescribed meets authorized helicopter engines visibility,
      Returned mod env store 6 [prescribed, meets, authorized, helicopter, engines, visibility]
        (One.words (minima prescribed meets authorized helicopter engines visibility))) ∧
    (∀ env store published uses assigned, Returned mod env store 7 [published, uses, assigned]
      (One.words (departure published uses assigned))) ∧
    (∀ env store part procedure subpartI homeState assigned,
      Returned mod env store 8 [part, procedure, subpartI, homeState, assigned]
        (One.words (obstacle part procedure subpartI homeState assigned))) ∧
    (∀ env store prescribed reported categoryII,
      Returned mod env store 9 [prescribed, reported, categoryII]
        (One.words (conversion prescribed reported categoryII))) ∧
    (∀ env store rvr, Returned mod env store 11 [rvr] (Two.words (rvrRow rvr))) ∧
    (∀ env store rvr measured, Returned mod env store 12 [rvr, measured]
      (One.words (visibility rvr measured))) ∧
    (∀ env store specified meetsSpecs meetsParts cleared,
      Returned mod env store 13 [specified, meetsSpecs, meetsParts, cleared]
        (One.words (weather121 specified meetsSpecs meetsParts cleared))) ∧
    (∀ env store meetsSpecs cleared, Returned mod env store 14 [meetsSpecs, cleared]
      (One.words (weather125 meetsSpecs cleared))) ∧
    (∀ env store s, Returned mod env store 15 [s] (One.words (source s))) ∧
    (∀ env store a b c d e f, Returned mod env store 16 [a, b, c, d, e, f]
      (One.words (straightIn a b c d e f))) ∧
    (∀ env store p m a b c d e f, Returned mod env store 17 [p, m, a, b, c, d, e, f]
      (One.words (takeoff135 p m a b c d e f)))

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial,
    scope_call, minima_call, departure_call, obstacle_call, conversion_call, rvrRow_call,
    visibility_call, weather121_call, weather125_call, source_call, straightIn_call,
    takeoff135_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms scope_call
#print axioms minima_call
#print axioms departure_call
#print axioms obstacle_call
#print axioms conversion_call
#print axioms rvrRow_call
#print axioms visibility_call
#print axioms weather121_call
#print axioms weather125_call
#print axioms source_call
#print axioms straightIn_call
#print axioms takeoff135_call
#print axioms behavior
#print axioms interface

end Demos.ATC.TakeoffWeather.Words
