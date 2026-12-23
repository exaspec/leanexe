module

public import DirectX86.RefReady

/-! A functional specification of the scan and its exact heap writes.
The index in the trace counts fields, independent of machine steps. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {s a : Snapshot α} {X : Setting} {l : Layout} {base : U64}
  {r b c : IntRegs} {v w u : MachineView} {k : Nat}

def Snapshot.scanStep (s : Snapshot α) :=
  if bit (s.ws 7) (s.ws 9) = 0 then s.skip.inc
  else if s.child = 0 then s.nullRead.inc else s.linked.inc

def Snapshot.walk (s : Snapshot α) : Nat → Snapshot α
  | 0 => s
  | k+1 => (s.walk k).scanStep

def Snapshot.writes (s : Snapshot α) : Prop :=
  bit (s.ws 7) (s.ws 9) ≠ 0 ∧ s.child ≠ 0

def Effect (X : Setting) (l : Layout) (base : U64) (s : Snapshot α)
    (v w : MachineView) : Prop :=
  (s.writes ∧ Update X l.sp l.n (s.dest base) (s.ws 2).toBitVec v w) ∨
  (¬s.writes ∧ Outside X l.sp l.n v w)

inductive History (X : Setting) (l : Layout) (base : U64) (a : Snapshot α)
    (v : MachineView) : Nat → MachineView → Prop where
  | start {w : MachineView} (out : Outside X l.sp l.n v w) : History X l base a v 0 w
  | step {k : Nat} {w u : MachineView} (prev : History X l base a v k w) (eff : Effect X l base (a.walk k) w u) :
      History X l base a v (k+1) u

theorem History.frame (h : History X l base a v k w) (out : Outside X l.sp l.n w u) :
    History X l base a v k u := by
  cases h with
  | start f => exact .start (f.trans out)
  | step prev eff =>
    refine .step prev ?_
    rcases eff with ⟨yes, before, after, p, store, q⟩ | ⟨no, f⟩
    · exact .inl ⟨yes, before, after, p, store, q.trans out⟩
    · exact .inr ⟨no, f.trans out⟩

theorem History.keep (h : History X l base a v k w)
    {kind : AccessKind} {addr : Nat} {bytes : List Byte}
    (data : PointsTo v.kernel.space X.footprint v.mem kind addr bytes)
    (frame : addr + bytes.length ≤ l.sp.toNat ∨ l.sp.toNat + 8*l.n ≤ addr)
    (heap : ∀ i, i < k → (a.walk i).writes →
      addr + bytes.length ≤ ((a.walk i).dest base).toNat ∨
      ((a.walk i).dest base).toNat + 8 ≤ addr) :
    PointsTo w.kernel.space X.footprint w.mem kind addr bytes := by
  induction h with
  | start out => exact out.keep data frame
  | @step i _ _ _ eff ih =>
    have before := ih (fun j lt => heap j (by omega))
    rcases eff with ⟨yes, update⟩ | ⟨_, out⟩
    · exact update.keep before frame (heap i (by omega) yes)
    · exact out.keep before frame

def Progress (X : Setting) (l : Layout) (base : U64) (a : Snapshot α)
    (r : IntRegs) (v : MachineView) : Invariant α :=
  fun s b w => Ready X l base s b w ∧ preserve r b ∧
    ∃ k, s = a.walk k ∧ (s.ws 9).toNat = (a.ws 9).toNat + k ∧ History X l base a v k w

theorem progress_stable : Stable X l (Progress X l base a r v) := by
  rintro s b c w u ⟨ready, regs, k, eq, count, trace⟩ keep out
  exact ⟨ready.frame (fun g p q _ => keep g p q) out,
    fun g p q d => (keep g p q).trans (regs g p q d), k, eq, count, trace.frame out⟩

theorem progress_next {t : Snapshot α} (h : Progress X l base a r v s b w)
    (lt : s.ws 9 < s.ws 6) (next : Ready X l base t.inc c u)
    (index : t.ws 9 = s.ws 9) (step : s.scanStep = t.inc)
    (regs : preserve b c) (eff : Effect X l base s w u) :
    Progress X l base a r v t.inc c u := by
  obtain ⟨_, prev, k, eq, count, trace⟩ := h
  subst s
  refine ⟨next, fun g p q d => (regs g p q d).trans (prev g p q d),
    k+1, step.symm, ?_, .step trace eff⟩
  change (t.ws 9 + 1).toNat = _
  rw [index, UInt64.toNat_add]
  change ((a.walk k).ws 9).toNat < ((a.walk k).ws 6).toNat at lt
  have bound := ((a.walk k).ws 6).toNat_lt
  change (_ + 1) % 2^64 = _
  omega

#print axioms History.keep
#print axioms progress_stable
#print axioms progress_next

end LeanExe.X86.Loop
