module

public import Demos.ATC.ConflictVerified
public import Verified.Call
public import Demos.ATC.ConflictProof

@[expose] public section

namespace Demos.ATC.Conflict

open Wasm LeanExe.Pipeline

/-- Function `i` of the module maps these words to those words, whatever the store, and leaves
the store as it was. -/
def Gives (mod : Wasm.Module) (i : Nat) (args outs : List UInt64) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    Runs false env mod i store (args.map Value.i64).reverse fun final vs =>
      final = store ∧ vs = (outs.map Value.i64).reverse

theorem approach_call (dLo dHi vLo vHi gLo gHi : UInt64) :
    Gives compiled.module 2 [dLo, dHi, vLo, vHi, gLo, gHi] [approach dLo dHi vLo vHi gLo gHi] := by
  intro env store
  have h := compiled.approach.pure env store (dLo, dHi, vLo, vHi, gLo, gHi)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem elapsed_call (s₀ s₁ t₀ t₁ d : UInt64) :
    Gives compiled.module 3 [s₀, s₁, t₀, t₁, d] [Vortex.elapsed s₀ s₁ t₀ t₁ d] := by
  intro env store
  have h := compiled.elapsed.pure env store (s₀, s₁, t₀, t₁, d)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem either_call (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : UInt64) :
    Gives compiled.module 10 [a₀, a₁, b₀, b₁, c₀, c₁, d₀, d₁] [either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁] := by
  intro env store
  have h := compiled.either.pure env store (a₀, a₁, b₀, b₁, c₀, c₁, d₀, d₁)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem reading_call (prior code : UInt64) :
    Gives compiled.module 5 [prior, code] [reading prior code] := by
  intro env store
  have h := compiled.reading.pure env store (prior, code)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem start_call (complete : UInt64) :
    Gives compiled.module 7 [complete] [(start complete).1, (start complete).2] := by
  intro env store
  have h := compiled.start.pure env store complete
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem gather_call (worst who code id : UInt64) :
    Gives compiled.module 8 [worst, who, code, id]
      [(gather worst who code id).1, (gather worst who code id).2] := by
  intro env store
  have h := compiled.gather.pure env store (worst, who, code, id)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! ## The host's sequence of calls -/

def ReadingCall (mod : Wasm.Module) (r : Reading) (w : UInt64) : Prop :=
  match r with
  | .motion b => Gives mod 2 [b.dLo, b.dHi, b.vLo, b.vHi, b.gLo, b.gHi] [w]
  | .events s₀ s₁ t₀ t₁ => Gives mod 3 [s₀, s₁, t₀, t₁, 0] [w]
  | .either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ => Gives mod 10 [a₀, a₁, b₀, b₁, c₀, c₁, d₀, d₁] [w]

/-- Each reading is assessed and passed to `reading` with the word from the previous call. -/
def PairCalls (mod : Wasm.Module) : UInt64 → List Reading → UInt64 → Prop
  | a, [], w => w = a
  | a, r :: rs, w => ∃ x y, ReadingCall mod r x ∧ Gives mod 5 [a, x] [y] ∧ PairCalls mod y rs w

/-- Each pair's word is passed to `gather` with the two words from the previous call. -/
def RosterCalls (mod : Wasm.Module) : UInt64 × UInt64 → List Pair → UInt64 × UInt64 → Prop
  | s, [], w => w = s
  | s, p :: ps, w => ∃ (x : UInt64) (t : UInt64 × UInt64), PairCalls mod 0 p.readings x ∧
      Gives mod 8 [s.1, s.2, x, p.id] [t.1, t.2] ∧ RosterCalls mod t ps w

def Session (mod : Wasm.Module) (complete : UInt64) (ps : List Pair) (w : UInt64 × UInt64) : Prop :=
  ∃ s : UInt64 × UInt64, Gives mod 7 [complete] [s.1, s.2] ∧ RosterCalls mod s ps w

theorem reading_calls (r : Reading) : ReadingCall compiled.module r r.assess := by
  cases r with
  | motion b => exact approach_call b.dLo b.dHi b.vLo b.vHi b.gLo b.gHi
  | events s₀ s₁ t₀ t₁ => exact elapsed_call s₀ s₁ t₀ t₁ 0
  | either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ => exact either_call a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁

theorem pair_calls (rs : List Reading) (a : UInt64) :
    PairCalls compiled.module a rs (rs.foldl (fun a r => reading a r.assess) a) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => exact ⟨_, _, reading_calls r, reading_call _ _, ih _⟩

theorem roster_calls (ps : List Pair) (s : UInt64 × UInt64) :
    RosterCalls compiled.module s ps
      (ps.foldl (fun s p => gather s.1 s.2 p.assess p.id) s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ⟨_, _, pair_calls p.readings 0, gather_call _ _ _ _, ih _⟩

theorem session (complete : UInt64) (ps : List Pair) :
    Session compiled.module complete ps (verdict complete ps) :=
  ⟨_, start_call complete, roster_calls ps _⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "approach", 2), (0, "elapsed", 3), (0, "reading", 5),
    (0, "start", 7), (0, "gather", 8), (0, "either", 10), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "approach" = some 2 ∧ mod.findExport "elapsed" = some 3 ∧
    mod.findExport "reading" = some 5 ∧ mod.findExport "start" = some 7 ∧
    mod.findExport "gather" = some 8 ∧ mod.findExport "either" = some 10 ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-- The calls for any roster return a verdict that is quiet exactly when the roster is complete
and every pair is safe, and that is an alert exactly when some pair is unsafe and then names one. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (complete : UInt64) (ps : List Pair), ∃ w : UInt64 × UInt64, Session mod complete ps w ∧
    (w.1 = 1 ↔ complete = 1 ∧ ∀ p ∈ ps, p.Safe) ∧
    (w.1 = 2 ↔ ∃ p ∈ ps, p.Unsafe) ∧
    (w.1 = 2 → ∃ p ∈ ps, p.id = w.2 ∧ p.Unsafe)

theorem behavior : Behavior compiled.module := fun complete ps =>
  ⟨_, session complete ps, quiet_iff complete ps, alert_iff complete ps, alert_names complete ps⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Conflict
