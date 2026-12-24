module

public import Demos.ATC.Verified
public import Verified.Call

@[expose] public section

/-! Talos puts the host’s last argument first on the operand stack.
The call theorems quantify over host environments and stores with unit
host state.  Both exports preserve that store. -/

namespace Demos.ATC.Export

open Wasm LeanExe.Pipeline _root_.Demos.ATC _root_.Demos.ATC.Words _root_.Demos.ATC.Verified

/-- The function exports `alloc`, `release`, `crossing`, and `wake`, the global exports
`allocCount` and `freeCount`, and the memory export, as kind, name, and index. -/
def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "crossing", 3), (0, "wake", 7), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

/-- Nine words to one word. -/
def signature : Wasm.FuncType := ⟨List.replicate 9 .i64, [.i64]⟩

/-- Eleven words to one word. -/
def wakeSignature : Wasm.FuncType := ⟨List.replicate 11 .i64, [.i64]⟩

/-- Both names, signatures, and call properties refer to one module.
The initial store meets the allocator invariant.  The calls preserve
every store under the unit host state used by the compiler. -/
def Interface (m : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module m ∧ Wasm.Encoding.Spec.exports m = inventory ∧
    m.findExport "crossing" = some 3 ∧ m.findExport "wake" = some 7 ∧
    m.imports = [] ∧ (Wasm.Encoding.Spec.Validity.functionTypes m)[3]? = some signature ∧
    (Wasm.Encoding.Spec.Validity.functionTypes m)[7]? = some wakeSignature ∧
    Wasm.Encoding.Spec.dataSegments m = [] ∧ m.startFunc = none ∧
    _root_.Verified.Ready m [] (_root_.Verified.initialHeap []) m.initialStore ∧
    (∀ (env : HostEnv Unit) (store : Store Unit)
      (valid gap same conditional approved passed due issued reserved : UInt64),
      Runs false env m 3 store
        ([valid, gap, same, conditional, approved, passed, due, issued, reserved].map .i64).reverse
        fun final values => final = store ∧
          values = [.i64 (if [valid, gap, same, conditional, approved, passed, due, issued,
            reserved] = accepting then 1 else 0)]) ∧
    ∀ (env : HostEnv Unit) (store : Store Unit)
      (sameRunway distinctOps distinctAircraft full timeMethod lead following startLo startHi
        nowLo nowHi : UInt64),
      Runs false env m 7 store
        ([sameRunway, distinctOps, distinctAircraft, full, timeMethod, lead, following, startLo,
          startHi, nowLo, nowHi].map .i64).reverse
        fun final values => final = store ∧
          (values = [.i64 1] ↔ WakeWords sameRunway distinctOps distinctAircraft full timeMethod
            lead following startLo startHi nowLo nowHi) ∧
          (values = [.i64 0] ↔ ¬ WakeWords sameRunway distinctOps distinctAircraft full
            timeMethod lead following startLo startHi nowLo nowHi)

theorem exports_eq : Wasm.Encoding.Spec.exports compiled.module = inventory := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem functionExports_eq :
    compiled.module.exports = [⟨"alloc", 0⟩, ⟨"release", 1⟩, ⟨"crossing", 3⟩, ⟨"wake", 7⟩] := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem findExport_eq : compiled.module.findExport "crossing" = some 3 := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem findWake_eq : compiled.module.findExport "wake" = some 7 := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem imports_eq : compiled.module.imports = [] := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem signature_eq :
    (Wasm.Encoding.Spec.Validity.functionTypes compiled.module)[3]? = some signature := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem wakeSignature_eq :
    (Wasm.Encoding.Spec.Validity.functionTypes compiled.module)[7]? = some wakeSignature := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem dataSegments_eq : Wasm.Encoding.Spec.dataSegments compiled.module = [] := by
  rw [compiled.module_eq_stated]; decide +kernel

theorem start_eq : compiled.module.startFunc = none := compiled.validity.shape.start

/-- The store in which the module starts meets the allocator's invariant, with the memory's cap
at most 65,535 pages. -/
theorem ready_initial : _root_.Verified.Ready compiled.module compiled.tables
    (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore :=
  compiled.initial

/-- Function 3 returns the word of `crossing` on raw words. -/
theorem crossing_call_word (env : HostEnv Unit) (store : Store Unit)
    (valid gap same conditional approved passed due issued reserved : UInt64) :
    Runs false env compiled.module 3 store
      ([valid, gap, same, conditional, approved, passed, due, issued, reserved].map .i64).reverse
      fun final values => final = store ∧
        values = [.i64 (crossing valid gap same conditional approved passed due issued reserved)] :=
  (compiled.crossing.pure env store
    (valid, gap, same, conditional, approved, passed, due, issued, reserved)).mono
    fun _ values ⟨hs, hv⟩ => ⟨hs, by simpa [Scalar.values] using congrArg List.reverse hv⟩

/-- The export `crossing` returns 1 at `accepting` and 0 at every other nine words. -/
theorem crossing_call (env : HostEnv Unit) (store : Store Unit)
    (valid gap same conditional approved passed due issued reserved : UInt64) :
    Runs false env compiled.module 3 store
      ([valid, gap, same, conditional, approved, passed, due, issued, reserved].map .i64).reverse
      fun final values => final = store ∧
        values = [.i64 (if [valid, gap, same, conditional, approved, passed, due, issued,
          reserved] = accepting then 1 else 0)] :=
  (crossing_call_word env store valid gap same conditional approved passed due issued
    reserved).mono fun _ _ ⟨hs, hv⟩ => ⟨hs, by rw [hv, crossing_eq]⟩

theorem flat_bool (b : Bool) : (Flat.flat b : UInt64) = word b := by
  cases b <;> rfl

/-- Function 2, internal, computes `crossingMet` on the compiler's words of its flags. -/
theorem crossingMet_call (env : HostEnv Unit) (store : Store Unit)
    (valid gap same conditional approved passed due issued reserved : Bool) :
    Runs false env compiled.module 2 store
      ([word valid, word gap, word same, word conditional, word approved, word passed, word due,
        word issued, word reserved].map .i64).reverse
      fun final values => final = store ∧
        values = [.i64 (word (crossingMet valid gap same conditional approved passed due issued
          reserved))] := by
  have h := compiled.crossingMet.pure env store
    (valid, gap, same, conditional, approved, passed, due, issued, reserved)
  simp only [Scalar.values, flat_bool, List.singleton_append] at h
  refine h.mono fun _ values ⟨hs, hv⟩ => ⟨hs, ?_⟩
  simpa [Scalar.values, flat_bool] using congrArg List.reverse hv

theorem singleton_i64 (x y : UInt64) : ([.i64 x] : List Value) = [.i64 y] ↔ x = y := by
  simp

/-- On the words of a state that represents a history, the export returns 1 exactly when the
policy allows the crossing and 0 exactly when it does not. -/
theorem crossing_call_policy {p : Plan} {h : History} {s : State} (rep : Represents p h s)
    (a : Airport) (c : Crossing) (cond : Bool) (env : HostEnv Unit) (store : Store Unit) :
    Runs false env compiled.module 3 store
      ([word (decide (p.Valid a)), word s.gap, word (decide (c = p.crossing)), word cond,
        word s.approved, word s.passed, word s.readbackDue, word s.issued,
        word s.reserved].map .i64).reverse
      fun final values => final = store ∧
        (values = [.i64 1] ↔ Policy.Allows a p h (.cross c cond)) ∧
        (values = [.i64 0] ↔ ¬ Policy.Allows a p h (.cross c cond)) :=
  (crossing_call_word env store _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨hs, hv⟩ => by
    rw [hv, singleton_i64, singleton_i64]
    exact ⟨hs, crossing_iff rep a c cond⟩

/-- After every finite input stream under a fixed plan, the journal is safe, and on the state's
words the export returns 1 exactly when the policy allows the crossing on the journal. -/
theorem crossing_call_reachable (a : Airport) (p : Plan) (inputs : List Input) (c : Crossing)
    (cond : Bool) (env : HostEnv Unit) (store : Store Unit) :
    let s := run a p inputs
    Safe a p (journal a p inputs) ∧
    Runs false env compiled.module 3 store
      ([word (decide (p.Valid a)), word s.gap, word (decide (c = p.crossing)), word cond,
        word s.approved, word s.passed, word s.readbackDue, word s.issued,
        word s.reserved].map .i64).reverse
      fun final values => final = store ∧
        (values = [.i64 1] ↔ Policy.Allows a p (journal a p inputs) (.cross c cond)) ∧
        (values = [.i64 0] ↔ ¬ Policy.Allows a p (journal a p inputs) (.cross c cond)) := by
  obtain ⟨safe, eq⟩ := run_sound a p inputs
  refine ⟨safe, ?_⟩
  rw [eq]
  exact crossing_call_policy (replay_represents p _) a c cond env store

/-- For every valid plan, after the plan's coordination and the designated departure's passage,
the policy allows the planned unconditional crossing and the export returns 1. -/
theorem crossing_call_positive {a : Airport} {p : Plan} (valid : p.Valid a) (env : HostEnv Unit)
    (store : Store Unit) :
    let inputs := [.observe (.verbalCross p), .observe (.passed p.behind p.crossing.point)]
    let s := run a p inputs
    Policy.Allows a p (journal a p inputs) (.cross p.crossing false) ∧
    Runs false env compiled.module 3 store
      ([word (decide (p.Valid a)), word s.gap, word (decide (p.crossing = p.crossing)),
        word false, word s.approved, word s.passed, word s.readbackDue, word s.issued,
        word s.reserved].map .i64).reverse
      fun final values => final = store ∧ values = [.i64 1] := by
  obtain ⟨_, one, allowed⟩ := crossing_positive valid
  exact ⟨allowed, (crossing_call_word env store _ _ _ _ _ _ _ _ _).mono
    fun _ _ ⟨hs, hv⟩ => ⟨hs, by rw [hv, one]⟩⟩

/-- Function 7 returns the word of `wake` on raw words. -/
theorem wake_call_word (env : HostEnv Unit) (store : Store Unit)
    (sameRunway distinctOps distinctAircraft full timeMethod lead following startLo startHi
      nowLo nowHi : UInt64) :
    Runs false env compiled.module 7 store
      ([sameRunway, distinctOps, distinctAircraft, full, timeMethod, lead, following, startLo,
        startHi, nowLo, nowHi].map .i64).reverse
      fun final values => final = store ∧
        values = [.i64 (wake sameRunway distinctOps distinctAircraft full timeMethod lead
          following startLo startHi nowLo nowHi)] :=
  (compiled.wake.pure env store
    (sameRunway, distinctOps, distinctAircraft, full, timeMethod, lead, following, startLo,
      startHi, nowLo, nowHi)).mono
    fun _ values ⟨hs, hv⟩ => ⟨hs, by simpa [Scalar.values] using congrArg List.reverse hv⟩

/-- The export `wake` returns 1 exactly when `WakeWords` holds of its eleven words and 0 exactly
when it does not. -/
theorem wake_call (env : HostEnv Unit) (store : Store Unit)
    (sameRunway distinctOps distinctAircraft full timeMethod lead following startLo startHi
      nowLo nowHi : UInt64) :
    Runs false env compiled.module 7 store
      ([sameRunway, distinctOps, distinctAircraft, full, timeMethod, lead, following, startLo,
        startHi, nowLo, nowHi].map .i64).reverse
      fun final values => final = store ∧
        (values = [.i64 1] ↔ WakeWords sameRunway distinctOps distinctAircraft full timeMethod
          lead following startLo startHi nowLo nowHi) ∧
        (values = [.i64 0] ↔ ¬ WakeWords sameRunway distinctOps distinctAircraft full
          timeMethod lead following startLo startHi nowLo nowHi) :=
  (wake_call_word env store _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨hs, hv⟩ => by
    rw [hv, singleton_i64, singleton_i64]
    exact ⟨hs, wake_iff _ _ _ _ _ _ _ _ _ _ _⟩

theorem tables_eq : compiled.tables = [] := rfl

theorem interface : Interface compiled.module :=
  ⟨compiled.validity, exports_eq, findExport_eq, findWake_eq, imports_eq, signature_eq,
    wakeSignature_eq, dataSegments_eq, start_eq, tables_eq ▸ ready_initial,
    crossing_call, wake_call⟩

/-- Function 5, internal, computes `wakeMet` on the compiler's words of its flags and of its
categories, which `flat_wakeClass` states. -/
theorem wakeMet_call (env : HostEnv Unit) (store : Store Unit)
    (sameRunway distinctOps distinctAircraft full timeMethod : Bool) (lead following : WakeClass)
    (startLo startHi nowLo nowHi : UInt64) :
    Runs false env compiled.module 5 store
      ([word sameRunway, word distinctOps, word distinctAircraft, word full, word timeMethod,
        classWord lead, classWord following, startLo, startHi, nowLo, nowHi].map .i64).reverse
      fun final values => final = store ∧
        values = [.i64 (word (wakeMet sameRunway distinctOps distinctAircraft full timeMethod
          lead following startLo startHi nowLo nowHi))] := by
  have h := compiled.wakeMet.pure env store
    (sameRunway, distinctOps, distinctAircraft, full, timeMethod, lead, following, startLo,
      startHi, nowLo, nowHi)
  simp only [Scalar.values, flat_bool, flat_wakeClass, List.singleton_append] at h
  refine h.mono fun _ values ⟨hs, hv⟩ => ⟨hs, ?_⟩
  simpa [Scalar.values, flat_bool] using congrArg List.reverse hv

/-- On the typed encoding of a departure pair, the internal function 5 returns 1 exactly when
`Wake.assess` reports the interval met, by `Words.wakeMet_iff`, and 0 exactly when it does not. -/
theorem wakeMet_call_assess (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) (env : HostEnv Unit)
    (store : Store Unit) :
    Runs false env compiled.module 5 store
      ([word (decide (leader.runway = follower.runway)),
        word (decide (leader.operation ≠ follower.operation)),
        word (decide (leader.aircraft ≠ follower.aircraft)), word full, word timeMethod,
        classWord lead, classWord following, startLo, startHi, nowLo, nowHi].map .i64).reverse
      fun final values => final = store ∧
        (values = [.i64 1] ↔ Wake.assess (pair leader follower full timeMethod lead following
          startLo startHi nowLo nowHi) = .intervalMet) ∧
        (values = [.i64 0] ↔ Wake.assess (pair leader follower full timeMethod lead following
          startLo startHi nowLo nowHi) ≠ .intervalMet) :=
  (wakeMet_call env store _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨hs, hv⟩ => by
    rw [hv, singleton_i64, singleton_i64, word_eq_one, word_eq_zero, ← Bool.not_eq_true,
      wakeMet_iff]
    exact ⟨hs, Iff.rfl, Iff.rfl⟩

/-- On the typed encoding of a departure pair, the export `wake` returns 1 exactly when
`Wake.assess` reports the interval met, which by `Wake.assess_iff` holds exactly when the pair is
valid and an interval of `FAA.WakeInterval` has elapsed for every admitted roll start and current
time, and it returns 0 exactly when the assessment reports anything else. -/
theorem wake_call_assess (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) (env : HostEnv Unit)
    (store : Store Unit) :
    Runs false env compiled.module 7 store
      ([word (decide (leader.runway = follower.runway)),
        word (decide (leader.operation ≠ follower.operation)),
        word (decide (leader.aircraft ≠ follower.aircraft)), word full, word timeMethod,
        classWord lead, classWord following, startLo, startHi, nowLo, nowHi].map .i64).reverse
      fun final values => final = store ∧
        (values = [.i64 1] ↔ Wake.assess (pair leader follower full timeMethod lead following
          startLo startHi nowLo nowHi) = .intervalMet) ∧
        (values = [.i64 1] ↔
          (pair leader follower full timeMethod lead following startLo startHi nowLo nowHi).Valid ∧
          ∃ n, FAA.WakeInterval lead following n ∧
            Wake.Elapsed (pair leader follower full timeMethod lead following startLo startHi
              nowLo nowHi) n) ∧
        (values = [.i64 0] ↔ Wake.assess (pair leader follower full timeMethod lead following
          startLo startHi nowLo nowHi) ≠ .intervalMet) :=
  (wake_call_word env store _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨hs, hv⟩ => by
    rw [hv, singleton_i64, singleton_i64]
    exact ⟨hs, wake_assess leader follower full timeMethod lead following startLo startHi nowLo
      nowHi⟩

/-- For every pair with an interval of `n` seconds and every ordered start window with room for
`n` seconds before the largest word, the export returns 1 when the current time is the latest
start plus `n` and 0 one second earlier. -/
theorem wake_call_boundary {lead following : WakeClass} {n : Nat}
    (e : FAA.WakeInterval lead following n) {startLo startHi now : UInt64}
    (hs : startLo ≤ startHi) (room : startHi.toNat + n = now.toNat) (env : HostEnv Unit)
    (store : Store Unit) :
    Runs false env compiled.module 7 store
      ([1, 1, 1, 1, 1, classWord lead, classWord following, startLo, startHi, now,
        now].map .i64).reverse (fun final values => final = store ∧ values = [.i64 1]) ∧
    Runs false env compiled.module 7 store
      ([1, 1, 1, 1, 1, classWord lead, classWord following, startLo, startHi, now - 1,
        now - 1].map .i64).reverse (fun final values => final = store ∧ values = [.i64 0]) := by
  obtain ⟨one, zero⟩ := wake_boundary e hs room
  exact ⟨(wake_call_word env store _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨hs, hv⟩ => ⟨hs, by
      rw [hv, one]⟩,
    (wake_call_word env store _ _ _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨hs, hv⟩ => ⟨hs, by
      rw [hv, zero]⟩⟩

#print axioms interface
#print axioms crossingMet_call
#print axioms crossing_call_policy
#print axioms crossing_call_reachable
#print axioms crossing_call_positive
#print axioms wake_call
#print axioms wakeMet_call
#print axioms wakeMet_call_assess
#print axioms wake_call_assess
#print axioms wake_call_boundary
#print axioms ready_initial

end Demos.ATC.Export
