module

public import DirectX86.StageFlow

/-! Compose a straight-line local update with a structured block. The
boundary includes the exact frame and intermediate assembler state. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Dispatch LeanExe.X86.Native LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Bounds

def initProgram : Wasm.Program := [.constI64 0, .localSet 9]
def enclosure (p : Wasm.Program) : Wasm.Program := [.block 0 0 [stmt p]]

def initialized := Slot.extend blockBuilder initBytes 14

variable {α : Type} {s : Snapshot α} {m : Wasm.Module} {l : Layout}

def input (l : Layout) (X : Setting) (base : U64) (s : Snapshot α)
    (r : IntRegs) (v : MachineView) (fuel : Nat) : Native.Relation α :=
  boundary s.st s.frame fun b w => b = r ∧ w = v ∧ Sized s ∧
    Plan X l.entered base b w [] s.reset ∧ (s.ws 6).toNat + 2 ≤ fuel ∧
    At X l.start l.entered.text l.sp l.n s.ws l.pre.length b w

def resultAt (l : Layout) (X : Setting) (base : U64) (s : Snapshot α)
    (r : IntRegs) (v : MachineView) : Native.Relation α :=
  let t := s.reset.walk (s.ws 6).toNat
  boundary t.st t.frame fun b w => Indexed t ∧ t.ws 9 = s.ws 6 ∧ t.ws 6 = s.ws 6 ∧
    l.entered.Here X 1272 (tested t.ws) b w ∧ preserve r b ∧
    History X l.entered base s.reset v (s.ws 6).toNat w

def scanContext (m : Wasm.Module) (env : Wasm.HostEnv α) (X : Setting) (fuel : Nat) :
    Native.Context α := ⟨m, slotFrame, 8, [], [], env, fuel+3, X⟩

theorem reset_flow (m : Wasm.Module) (size : Sized s) {n : Nat} (room : 16 ≤ n) :
    Flow ⟨m, slotFrame, 0, n, s.ps, s.ls⟩ (initialPoint s.ws) (initialPoint s.reset.ws)
      s.ps s.reset.ls initProgram initBytes 14 4 := by
  let c : Slot.Context := ⟨m, slotFrame, 0, n, s.ps, s.ls⟩
  let a := initialPoint (put s.ws 13 0)
  have fill := Segment.literal (c := c) (a := initialPoint s.ws) (dst := 13) 0 rfl
    (show 13 < n by omega) (by decide) (by decide +kernel)
  have set := Flow.write (c := c) (a := a) (ps := s.ps) (ls := s.reset.ls)
    (i := 9) (src := 13) false rfl (by exact Nat.zero_le _) rfl
    (show 13 < n by omega) (by decide)
    (by simp [Point.source, c, a, initialPoint, Point.top, put, size.params, size.locals,
      Snapshot.reset]) (by decide +kernel)
  exact fill.flow.append set

def atHeader (l : Layout) (X : Setting) (s : Snapshot α) (r : IntRegs) (v : MachineView) :=
  boundary s.reset.st s.reset.frame fun a u =>
    l.entered.Here X 0 s.reset.ws a u ∧ Keeps r a ∧ Outside X l.sp l.n v u

theorem init_stage (m : Wasm.Module) (size : Sized s) (room : 16 ≤ l.n)
    (env : Wasm.HostEnv α) (X : Setting) (base : U64) r v fuel :
    Stage (scanContext m env X fuel) initProgram blockBuilder initialized
      (input l X base s r v fuel) (atHeader l X s r v) := by
  have first := Stage.flow (reset_flow m size room) rfl rfl 8 [] blockBuilder
    s.st env (fuel+2) X l.start l.sp l.pre
    ((l.first ++ l.middle ++ l.last).map UInt8.toBitVec ++ l.post) r v
  refine first.consequence ?_ ?_
  · rintro st ls a u ⟨e1, e2, e3, e4, _, _, _, init⟩
    refine ⟨e1, e2, e3, e4, ?_⟩
    simpa only [Layout.entered, Layout.text, List.append_assoc, initialPoint] using init
  · rintro st ls a u ⟨e1, e2, atA, keep, out⟩
    refine ⟨e1, e2, ?_, keep, out⟩
    simpa only [Layout.Here, Layout.entered, Layout.text, List.append_assoc, List.length_append,
      List.length_map, Nat.add_zero, initialPoint] using atA

#print axioms reset_flow
#print axioms init_stage

theorem block_stage {d : Builder} {p : Wasm.Program}
    (compiled : (sequence m slotFrame 9 [] [] (counted p)).run blockBuilder = .ok (some [], d))
    (body : ScanRun m l.entered p) (room : 16 ≤ l.n)
    (env : Wasm.HostEnv α) (X : Setting) (base : U64) r v fuel
    (size : Sized s) (plan : Plan X l.entered base r v [] s.reset)
    (enough : (s.ws 6).toNat + 2 ≤ fuel) :
    Stage (scanContext m env X fuel) (enclosure p) initialized d
      (atHeader l X s r v) (resultAt l X base s r v) := by
  constructor
  · have eq := (init_stage m size room env X base r v fuel).resume (enclosure p)
    exact eq.symm.trans compiled
  rintro st ls a u ⟨e1, e2, atA, keep, out⟩
  subst st ls
  have ready := plan.ready.frame (b := a) (fun g x y _ => keep g x y) out
  have count : s.reset.remaining = (s.ws 6).toNat := by
    change (s.ws 6).toNat - 0 = _
    rfl
  have loop := body env X base s.reset a u fuel size.reset ready (Nat.zero_le _)
    (by rwa [count]) atA
  rw [count] at loop
  refine loop.bind ?_
  rintro b w ⟨idx, full, width, endAt, regs, history, was⟩
  refine .done ⟨_, _, ⟨rfl, rfl, idx, full, width, endAt,
    fun g x y z => (regs g x y z).trans (keep g x y), history.before out⟩, ?_⟩
  exact fun rest => block_break (s := s.reset) (t := s.reset.walk (s.ws 6).toNat) rest was

theorem composed_scan {d : Builder} {p : Wasm.Program}
    (compiled : (sequence m slotFrame 9 [] [] (counted p)).run blockBuilder = .ok (some [], d))
    (body : ScanRun m l.entered p) (room : 16 ≤ l.n)
    (env : Wasm.HostEnv α) (X : Setting) (base : U64) r v fuel
    (size : Sized s) (plan : Plan X l.entered base r v [] s.reset)
    (enough : (s.ws 6).toNat + 2 ≤ fuel) :
    Stage (scanContext m env X fuel) (counted p) blockBuilder d
      (input l X base s r v fuel) (resultAt l X base s r v) :=
  (init_stage m size room env X base r v fuel).append
    (block_stage compiled body room env X base r v fuel size plan enough)

#print axioms block_stage
#print axioms composed_scan

end LeanExe.X86.Loop
