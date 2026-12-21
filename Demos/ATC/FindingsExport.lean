module

public import Demos.ATC.FindingsVerified
public import Verified.Call

@[expose] public section

namespace Demos.ATC.Findings

open Wasm LeanExe.Pipeline


def combineCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (prior observation : UInt64),
    let out := combine prior observation
    Runs false env mod 2 store
      ([prior, observation].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem combine_call : combineCall compiled.module := by
  intro env store prior observation
  have h := compiled.combine.pure env store (prior, observation)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def requireRowCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (prior required finding : UInt64),
    let out := requireRow prior required finding
    Runs false env mod 3 store
      ([prior, required, finding].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem requireRow_call : requireRowCall compiled.module := by
  intro env store prior required finding
  have h := compiled.requireRow.pure env store (prior, required, finding)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def deadlineCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (now due present reported : UInt64),
    let out := deadline now due present reported
    Runs false env mod 4 store
      ([now, due, present, reported].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem deadline_call : deadlineCall compiled.module := by
  intro env store now due present reported
  have h := compiled.deadline.pure env store (now, due, present, reported)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "combine", 2), (0, "requireRow", 3), (0, "deadline", 4),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "combine" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "requireRow" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "deadline" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    combineCall mod ∧ requireRowCall mod ∧ deadlineCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, combine_call, requireRow_call, deadline_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-- Each call consumes the preceding result for this row. -/
def Checks (m : Wasm.Module) (env : HostEnv Unit) (s : Store Unit) (prior : UInt64) :
    List Outcome → UInt64 → Prop
  | [], final => prior = final
  | x :: xs, final =>
    Runs false env m 2 s [.i64 (code x), .i64 prior] fun t vs =>
      t = s ∧ ∃ v, vs = [.i64 v] ∧ Checks m env s v xs final

theorem checks (env : HostEnv Unit) (s : Store Unit) (prior : UInt64) (xs : List Outcome) :
    Checks compiled.module env s prior xs
      (xs.foldl (fun v x => combine v (code x)) prior) := by
  induction xs generalizing prior with
  | nil => rfl
  | cons x xs ih =>
    rw [Checks]
    exact (combine_call env s prior (code x)).mono fun _ _ ⟨hs, hv⟩ =>
      ⟨hs, _, hv, ih (combine prior (code x))⟩

def Tests {α : Type} (m : Wasm.Module) (env : HostEnv Unit) (s : Store Unit)
    (worlds : List α) : List (Rule α) → Prop
  | [] => True
  | r :: rs =>
    Tests m env s worlds rs ∧
    Checks m env s 5 (worlds.map r.check) (result (worlds.map r.check)) ∧
    Runs false env m 3 s [.i64 (result (worlds.map r.check)),
        .i64 (if r.required then 1 else 0), .i64 (decision worlds rs)] fun t vs =>
      t = s ∧ vs = [.i64 (decision worlds (r :: rs))]

theorem tests {α : Type} (env : HostEnv Unit) (s : Store Unit)
    (worlds : List α) (rs : List (Rule α)) : Tests compiled.module env s worlds rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    rw [Tests]
    refine ⟨ih, checks env s 5 _, ?_⟩
    exact requireRow_call env s (decision worlds rs) (if r.required then 1 else 0)
      (result (worlds.map r.check))

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (s : Store Unit),
    (∀ (xs : List Outcome), Checks m env s 5 xs (result xs) ∧
      Exact xs (result xs) ∧ (result xs = 4 ↔ Disagree xs)) ∧
    (∀ (α : Type) (worlds : List α) (rs : List (Rule α)), Tests m env s worlds rs ∧
      (decision worlds rs = 1 ↔ worlds ≠ [] ∧
        ∀ r ∈ rs, r.required = true → ∀ w ∈ worlds, r.check w = .met)) ∧
    (∀ now due present reported : UInt64, present ≤ 1 ∧ (present = 0 → reported = 0) →
      Runs false env m 4 s [.i64 reported, .i64 present, .i64 due, .i64 now] fun t vs =>
        t = s ∧ ∃ v, vs = [.i64 v] ∧
          (v = 1 ↔ present = 1 ∧ reported ≤ now ∧ reported ≤ due) ∧
          (v = 2 ↔ due < now ∧ (present = 0 ∨ due < reported)) ∧
          (v = 3 ↔ now ≤ due ∧ (present = 0 ∨ now < reported)))

theorem behavior : Behavior compiled.module := by
  intro env s
  refine ⟨fun xs => ⟨checks env s 5 xs, characterize xs, unknown_iff xs⟩,
    fun _ ws rs => ⟨tests env s ws rs, endorse_iff ws rs⟩, fun now due present reported valid => ?_⟩
  exact (deadline_call env s now due present reported).mono fun _ _ ⟨hs, hv⟩ =>
    ⟨hs, _, hv, deadline_iff now due present reported valid⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Findings
