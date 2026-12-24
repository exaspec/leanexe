module

public import Demos.ATC.WindVerified
public import Verified.Call
public import Demos.ATC.WindProof

@[expose] public section

namespace Demos.ATC.Wind

open Wasm LeanExe.Pipeline


def bulletinCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (last now atis onAir toAll : UInt64),
    let out := bulletin last now atis onAir toAll
    Runs false env mod 2 store
      ([last, now, atis, onAir, toAll].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem bulletin_call : bulletinCall compiled.module := by
  intro env store last now atis onAir toAll
  have h := compiled.bulletin.pure env store (last, now, atis, onAir, toAll)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def directCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (sent broadcast received : UInt64),
    let out := direct sent broadcast received
    Runs false env mod 3 store
      ([sent, broadcast, received].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem direct_call : directCall compiled.module := by
  intro env store sent broadcast received
  have h := compiled.direct.pure env store (sent, broadcast, received)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def boundaryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (multiple quadrants airport displayed ordered : UInt64),
    let out := boundary multiple quadrants airport displayed ordered
    Runs false env mod 4 store
      ([multiple, quadrants, airport, displayed, ordered].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem boundary_call : boundaryCall compiled.module := by
  intro env store multiple quadrants airport displayed ordered
  have h := compiled.boundary.pure env store (multiple, quadrants, airport, displayed, ordered)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def specificCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested supplied : UInt64),
    let out := specific requested supplied
    Runs false env mod 5 store
      ([requested, supplied].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem specific_call : specificCall compiled.module := by
  intro env store requested supplied
  have h := compiled.specific.pure env store (requested, supplied)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ribbonCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (multiple advisory follows appropriate exact edge outsideMsg : UInt64),
    let out := ribbon multiple advisory follows appropriate exact edge outsideMsg
    Runs false env mod 6 store
      ([multiple, advisory, follows, appropriate, exact, edge,
      outsideMsg].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ribbon_call : ribbonCall compiled.module := by
  intro env store multiple advisory follows appropriate exact edge outsideMsg
  have h := compiled.ribbon.pure env store (multiple, advisory, follows, appropriate, exact,
      edge, outsideMsg)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def orientedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested judged issued : UInt64),
    let out := oriented requested judged issued
    Runs false env mod 7 store
      ([requested, judged, issued].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem oriented_call : orientedCall compiled.module := by
  intro env store requested judged issued
  have h := compiled.oriented.pure env store (requested, judged, issued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lineCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (faults withdrawn : UInt64),
    let out := line faults withdrawn
    Runs false env mod 8 store
      ([faults, withdrawn].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem line_call : lineCall compiled.module := by
  intro env store faults withdrawn
  have h := compiled.line.pure env store (faults, withdrawn)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def outageCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (faults inop likely stated : UInt64),
    let out := outage faults inop likely stated
    Runs false env mod 9 store
      ([faults, inop, likely, stated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem outage_call : outageCall compiled.module := by
  intro env store faults inop likely stated
  have h := compiled.outage.pure env store (faults, inop, likely, stated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def instructionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (contrary : UInt64),
    let out := instruction contrary
    Runs false env mod 10 store
      ([contrary].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem instruction_call : instructionCall compiled.module := by
  intro env store contrary
  have h := compiled.instruction.pure env store (contrary)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def otherCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (assumed control alert traffic : UInt64),
    let out := other assumed control alert traffic
    Runs false env mod 11 store
      ([assumed, control, alert, traffic].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem other_call : otherCall compiled.module := by
  intro env store assumed control alert traffic
  have h := compiled.other.pure env store (assumed, control, alert, traffic)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def resumeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (departure complete observed resumed alternate asked : UInt64),
    let out := resume departure complete observed resumed alternate asked
    Runs false env mod 12 store
      ([departure, complete, observed, resumed, alternate, asked].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem resume_call : resumeCall compiled.module := by
  intro env store departure complete observed resumed alternate asked
  have h := compiled.resume.pure env store (departure, complete, observed, resumed, alternate, asked)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "bulletin", 2), (0, "direct", 3), (0, "boundary", 4),
      (0, "specific", 5), (0, "ribbon", 6), (0, "oriented", 7), (0, "line", 8), (0, "outage", 9),
      (0, "instruction", 10), (0, "other", 11), (0, "resume", 12),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "bulletin" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "direct" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "boundary" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "specific" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ribbon" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "oriented" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "line" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "outage" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "instruction" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "other" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "resume" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    bulletinCall mod ∧ directCall mod ∧ boundaryCall mod ∧ specificCall mod ∧ ribbonCall mod ∧
      orientedCall mod ∧ lineCall mod ∧ outageCall mod ∧ instructionCall mod ∧ otherCall mod ∧
      resumeCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, bulletin_call, direct_call, boundary_call, specific_call, ribbon_call,
      oriented_call, line_call, outage_call, instruction_call, other_call, resume_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (last now atis onAir toAll : UInt64),
      Runs false env m 2 store
        ([last, now, atis, onAir, toAll].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (atis ≤ 1 ∧ onAir ≤ 1 ∧ toAll ≤ 1)
      (Bulletin last.toNat now.toNat (atis = 1) (onAir = 1) (toAll = 1)) r)) ∧
    (∀ (sent broadcast received : UInt64),
      Runs false env m 3 store
        ([sent, broadcast, received].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (sent ≤ 1 ∧ broadcast ≤ 1 ∧ received ≤ 1)
      (Direct (sent = 1) (broadcast = 1) (received = 1)) r)) ∧
    (∀ (multiple quadrants airport displayed ordered : UInt64),
      Runs false env m 4 store
        ([multiple, quadrants, airport, displayed, ordered].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (multiple ≤ 1 ∧ quadrants ≤ 1 ∧ airport ≤ 1 ∧ displayed ≤ 1 ∧ ordered ≤ 1)
      (Boundary (multiple = 1) (quadrants = 1) (airport = 1) (displayed = 1) (ordered = 1)) r)) ∧
    (∀ (requested supplied : UInt64),
      Runs false env m 5 store
        ([requested, supplied].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ supplied ≤ 1)
      (Specific (requested = 1) (supplied = 1)) r)) ∧
    (∀ (multiple advisory follows appropriate exact edge outsideMsg : UInt64),
      Runs false env m 6 store
        ([multiple, advisory, follows, appropriate, exact, edge, outsideMsg].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (multiple ≤ 1 ∧ advisory ≤ 1 ∧ follows ≤ 1 ∧ appropriate ≤ 1 ∧ exact ≤ 1 ∧ edge
              ≤ 1 ∧ outsideMsg ≤ 1)
      (Ribbon (multiple = 1) (advisory = 1) (follows = 1) (appropriate = 1) (exact = 1) (edge =
              1) (outsideMsg = 1)) r)) ∧
    (∀ (requested judged issued : UInt64),
      Runs false env m 7 store
        ([requested, judged, issued].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ judged ≤ 1 ∧ issued ≤ 1)
      (Oriented (requested = 1) (judged = 1) (issued = 1)) r)) ∧
    (∀ (faults withdrawn : UInt64),
      Runs false env m 8 store
        ([faults, withdrawn].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (faults ≤ 3 ∧ withdrawn ≤ 1)
      (Line faults.toNat (withdrawn = 1)) r)) ∧
    (∀ (faults inop likely stated : UInt64),
      Runs false env m 9 store
        ([faults, inop, likely, stated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (faults ≤ 3 ∧ inop ≤ 1 ∧ likely ≤ 1 ∧ stated ≤ 1)
      (Outage faults.toNat (inop = 1) (likely = 1) (stated = 1)) r)) ∧
    (∀ (contrary : UInt64),
      Runs false env m 10 store
        ([contrary].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (contrary ≤ 1)
      (Instruction (contrary = 1)) r)) ∧
    (∀ (assumed control alert traffic : UInt64),
      Runs false env m 11 store
        ([assumed, control, alert, traffic].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (assumed ≤ 1 ∧ control ≤ 1 ∧ alert ≤ 1 ∧ traffic ≤ 1)
      (Other (assumed = 1) (control = 1) (alert = 1) (traffic = 1)) r)) ∧
    (∀ (departure complete observed resumed alternate asked : UInt64),
      Runs false env m 12 store
        ([departure, complete, observed, resumed, alternate, asked].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (departure ≤ 1 ∧ complete ≤ 1 ∧ observed ≤ 1 ∧ resumed ≤ 1 ∧ alternate ≤ 1 ∧
              asked ≤ 1)
      (Resume (departure = 1) (complete = 1) (observed = 1) (resumed = 1) (alternate = 1) (asked
              = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro last now atis onAir toAll
    exact (bulletin_call env store last now atis onAir toAll).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, bulletin last now atis onAir toAll, hv,
        bulletin_exact last now atis onAir toAll⟩
  · intro sent broadcast received
    exact (direct_call env store sent broadcast received).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, direct sent broadcast received, hv,
        direct_exact sent broadcast received⟩
  · intro multiple quadrants airport displayed ordered
    exact (boundary_call env store multiple quadrants airport displayed ordered).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, boundary multiple quadrants airport displayed ordered, hv,
        boundary_exact multiple quadrants airport displayed ordered⟩
  · intro requested supplied
    exact (specific_call env store requested supplied).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, specific requested supplied, hv,
        specific_exact requested supplied⟩
  · intro multiple advisory follows appropriate exact edge outsideMsg
    exact (ribbon_call env store multiple advisory follows appropriate exact edge outsideMsg).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, ribbon multiple advisory follows appropriate exact edge outsideMsg, hv,
        ribbon_exact multiple advisory follows appropriate exact edge outsideMsg⟩
  · intro requested judged issued
    exact (oriented_call env store requested judged issued).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, oriented requested judged issued, hv,
        oriented_exact requested judged issued⟩
  · intro faults withdrawn
    exact (line_call env store faults withdrawn).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, line faults withdrawn, hv,
        line_exact faults withdrawn⟩
  · intro faults inop likely stated
    exact (outage_call env store faults inop likely stated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, outage faults inop likely stated, hv,
        outage_exact faults inop likely stated⟩
  · intro contrary
    exact (instruction_call env store contrary).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, instruction contrary, hv,
        instruction_exact contrary⟩
  · intro assumed control alert traffic
    exact (other_call env store assumed control alert traffic).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, other assumed control alert traffic, hv,
        other_exact assumed control alert traffic⟩
  · intro departure complete observed resumed alternate asked
    exact (resume_call env store departure complete observed resumed alternate asked).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, resume departure complete observed resumed alternate asked, hv,
        resume_exact departure complete observed resumed alternate asked⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Wind
