module

public import Demos.ATC.ControlVerified
public import Verified.Call

@[expose] public section

namespace Demos.ATC.Control

open Wasm LeanExe.Pipeline
open Demos.ATC.Transfer Demos.ATC.Readback

def handoffCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (owner radio action source target facts : UInt64),
    let out := handoff owner radio action source target facts
    Runs false env mod 4 store
      ([owner, radio, action, source, target, facts].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out.1, out.2.1, out.2.2].map Value.i64).reverse

theorem handoff_call : handoffCall compiled.module := by
  intro env store owner radio action source target facts
  have h := compiled.handoff.pure env store (owner, radio, action, source, target, facts)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def readbackCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (key state visit op bits : UInt64),
    let out := readback key state visit op bits
    Runs false env mod 5 store
      ([key, state, visit, op, bits].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out.1, out.2].map Value.i64).reverse

theorem readback_call : readbackCall compiled.module := by
  intro env store key state visit op bits
  have h := compiled.readback.pure env store (key, state, visit, op, bits)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "handoff", 4), (0, "readback", 5),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "handoff" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 6 .i64, List.replicate 3 .i64⟩ ∧
    mod.findExport "readback" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    handoffCall mod ∧ readbackCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, handoff_call, readback_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (s : Station) (qs : List Request) (q : Request),
      let now := qs.foldl step s
      let h := qs.foldl (record s) []
      let next := atHistory s (record s h q)
      Runs false env m 4 store
        ([now.control, now.radio, q.action, q.source, q.target, q.facts].map Value.i64).reverse
        fun final vs =>
          final = store ∧ ∃ code, vs = [.i64 code, .i64 next.radio, .i64 next.control] ∧
            (code = 1 ↔ Allows (atHistory s h) q)) ∧
    (∀ (k : UInt64) (xs : List Entry) (e : Entry),
      let h := reports k (e :: xs.reverse)
      Runs false env m 5 store
        ([k, execute k xs, e.key, tag e.report, Readback.facts e.report].map Value.i64).reverse
        fun final vs =>
          final = store ∧ vs = [.i64 1, .i64 (status h)] ∧
          ((status h = 1 ∨ status h = 2) ↔ Due h) ∧ (status h = 2 ↔ Ask h))

theorem behavior : Behavior compiled.module := by
  intro env store
  constructor
  · intro s qs q now h next
    refine (handoff_call env store now.control now.radio q.action q.source q.target
      q.facts).mono fun _ _ ⟨hs, hv⟩ => ?_
    refine ⟨hs, (reply now q).2.2, ?_, next_iff s qs q⟩
    have hen : now = atHistory s h := Transfer.history s qs []
    have hn : next = step now q := by rw [hen]; exact (step_record s h q).symm
    rw [hn, hv]
    rfl
  · intro k xs e h
    refine (readback_call env store k (execute k xs) e.key (tag e.report)
      (Readback.facts e.report)).mono fun _ _ ⟨hs, hv⟩ => ?_
    refine ⟨hs, ?_, (meaning h).1, (meaning h).2.1⟩
    have ht : update k (execute k xs) e = (status h, 1) := by
      rw [Readback.history]
      exact update_status k xs.reverse e
    unfold update at ht
    rw [hv, ht]
    rfl

#print axioms interface
#print axioms behavior

end Demos.ATC.Control
