module

public import Demos.ATC.StepVerified
public import Verified.Call

@[expose] public section

namespace Demos.ATC.Stream

open Wasm LeanExe.Pipeline

def arguments (site active : UInt64) (p : Fields) (state : UInt64) (m : Message) :
    List Value :=
  ([site, active] ++ p.words ++ [state, m.op, m.condition] ++ m.fields.words).map Value.i64

def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (site active : UInt64) (p : Fields) (state : UInt64) (m : Message)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 18 store (arguments site active p state m).reverse fun final vs =>
    final = store ∧ vs = [.i64 out.2, .i64 out.1]

theorem call (env : HostEnv Unit) (store : Store Unit) (site active : UInt64) (p : Fields)
    (state : UInt64) (m : Message) :
    Returned compiled.module env store site active p state m (process site active p state m) := by
  have h := compiled.transition.pure env store
    (site, active, p, state, m.op, m.condition, m.fields)
  exact h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, by
    simpa [Scalar.values, process] using congrArg List.reverse hv⟩

/-- A host passes the state returned by one call to the next.  Each call
leaves the store unchanged and returns one response after the state word. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (site active : UInt64) (p : Fields) :
    UInt64 → List Message → UInt64 → List UInt64 → Prop
  | s, [], last, rs => last = s ∧ rs = []
  | s, m :: ms, last, rs =>
    ∃ next r rest, rs = r :: rest ∧ Returned mod env store site active p s m (next, r) ∧
      Calls mod env store site active p next ms last rest

theorem calls_trace (env : HostEnv Unit) (store : Store Unit) (site active : UInt64)
    (p : Fields) (s : UInt64) (ms : List Message) :
    let out := trace (process site active p) s ms
    Calls compiled.module env store site active p s ms out.1 out.2 := by
  induction ms generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    let out := process site active p s m
    exact ⟨out.1, out.2, _, rfl, call env store site active p s m, ih out.1⟩

def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) {site active : UInt64} {p : Fields} {a : Airport},
    p.Table a site active → ∀ ms : List Message,
    let inputs := ms.map Message.input
    let h := journal a p.plan inputs
    let last := pack (replay p.plan h)
    Safe a p.plan h ∧
      Calls mod env store site active p 0 ms last
        ((trace (step a p.plan) initial inputs).2.map reply) ∧
      ∀ (m : Message) (cmd : Action), m.input = .propose cmd →
        Runs false env mod 18 store (arguments site active p last m).reverse fun final vs =>
          final = store ∧ vs = [.i64 (process site active p last m).2,
            .i64 (process site active p last m).1] ∧
            ((process site active p last m).2 = 1 ↔ Policy.Allows a p.plan h cmd)

theorem behavior : Behavior compiled.module := by
  intro env store site active p a table ms inputs h last
  obtain ⟨safe, state, _, responses⟩ := stream_sound table ms
  have ran := calls_trace env store site active p 0 ms
  dsimp only at ran
  rw [state, responses] at ran
  refine ⟨safe, ran, fun m cmd proposal => ?_⟩
  have accepted := next_accepted table ms m cmd proposal
  dsimp only at accepted
  rw [state] at accepted
  have one := call env store site active p last m
  unfold Returned at one
  exact one.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, hv, accepted⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "transition", 18),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "transition" = some 18 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 25 .i64, [.i64, .i64]⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store site active p state m,
      Returned mod env store site active p state m (process site active p state m)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms call
#print axioms behavior
#print axioms interface

end Demos.ATC.Stream
