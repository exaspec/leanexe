module

public import DirectX86.StringSave

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i k : Nat} {q : U64}
    {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words}
variable {us : Words}
open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V W : MachineView}
variable {len : Nat} {Q : Unit → Regs → InstrState → Prop}

def Wrote (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals : Words) (V : MachineView) (i : Nat) (m : Contents) :=
  ∃ W : MachineView, m = W.mem ∧ Outside X q count V W ∧
    ∃ after, Area X base code fromPtr q count vals (Copy.placed after vals i) W

def CanRestart (s : WpEnv) (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals : Words) (V : MachineView) (r : Regs) :=
  ∀ i (y : InstrState), i < count → y.saved = advance r fromPtr q count i →
    Wrote X base code fromPtr q count vals V i y.mem → s.Restarts y

def Result (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals : Words) (V : MachineView) (r : Regs) (len : Nat)
    (_ : Unit) (u : Regs) (y : InstrState) :=
  (∃ j, j < count ∧ y.saved = advance r fromPtr q count j) ∧
  ((u = advance (following r len) fromPtr q count count ∧
    Wrote X base code fromPtr q count vals V count y.mem) ∨
   ∃ i, (r.systemFlags.rf → 0 < i) ∧ i < count ∧ Wrote X base code fromPtr q count vals V i y.mem ∧
     ∃ b, (i = 0 → b = true) ∧ u = withRf (advance r fromPtr q count i) b)

theorem iter_step {next : Flags → Sem Unit}
    (maps : Mapped s X V)
    (start : s.env.start = r) (o : Ordinary s.config r)
    (resume : CanRestart s X base code fromPtr q count vals V r)
    (regs : Registers r fromPtr q count vals)
    (lt : i < count) (saved : x.saved = advance r fromPtr q count i)
    (wrote : Wrote X base code fromPtr q count vals V i x.mem) (rs : s.Restarts x)
    (more : ∀ d (y : InstrState), (r.systemFlags.rf → 0 < d) → d < count →
      ∀ j, j < count → y.saved = advance r fromPtr q count j →
      Wrote X base code fromPtr q count vals V d y.mem →
        s.Runs (next r.flags) (advance (following r len) fromPtr q count d) y Q)
    (finish : ∀ y : InstrState, y.saved = x.saved →
      Wrote X base code fromPtr q count vals V count y.mem →
        Q () (advance (following r len) fromPtr q count count) y) :
    s.Runs ((ins fromPtr).runBatch next) (advance (following r len) fromPtr q count i) x Q := by
  obtain ⟨W,mem,outside,ws,area⟩ := wrote
  have here : Mapped s X W := ⟨by rw [outside.kernel]; exact maps.space,maps.foot⟩
  have args : Registers (following r len) fromPtr q count vals := {regs with}
  have ok := advance_ordinary (config := s.config) (fromPtr := fromPtr) (q := q) (count := count) (k := i)
    (o.fetched len)
  have plain : Plain x.saved.user := by
    rw [saved]
    exact (advance_ordinary o).user
  rw [← operation_same (fromPtr := fromPtr) (i := i)]
  refine runBatch (area.suffix lt) here mem plain rs ok (args.advance i) (by omega)
    (window here area.dest (by rw [start,regs.cx]) (args.advance i).cx) ?_
  intro d us U y pos le eq seen out growth
  have active : r.systemFlags.rf → 0 < i+d := by
    rw [start] at pos
    intro rf
    have := pos rf
    omega
  obtain ⟨keep,after,full⟩ := area.extend lt growth out
  have post : Wrote X base code fromPtr q count vals V (i+d) y.mem :=
    ⟨U,seen,outside.trans keep,after,full⟩
  rw [advance_twice]
  constructor
  · intro smaller last read
    rw [StringInstr.probeLast,showsIfStoring]
    refine .bind (.bind (.lift ⟨trivial,fun b _ => ?_⟩))
    have lt' : i+d < count := by omega
    cases b
    · exact more _ _ active lt' i lt (eq.trans saved) post
    · change s.Runs (do Sem.commitProgress; Sem.lift last)
        (advance (following r len) fromPtr q count (i+d)) y
        (fun _ u z => s.Runs (next r.flags) u z Q)
      refine .bind (commit start o (eq.trans saved) ?_)
      let z := {y with saved := advance r fromPtr q count (i+d)}
      have plain' : Plain z.saved.user := (advance_ordinary (fromPtr := fromPtr) (q := q)
        (count := count) (k := i+d) o).user
      refine .lift (read.wp (x := z) seen plain' (resume _ _ lt' rfl post) (by simp) ?_)
      intro _ z' _ fresh same
      exact more _ z' active lt' _ lt' fresh ⟨U,same.trans seen,outside.trans keep,after,full⟩
  · intro all
    rw [show i+d = count by omega] at post ⊢
    exact finish _ eq post

theorem iterate
    (maps : Mapped s X V)
    (start : s.env.start = r) (o : Ordinary s.config r)
    (regs : Registers r fromPtr q count vals)
    (resume : CanRestart s X base code fromPtr q count vals V r)
    (lt : i < count) (saved : x.saved = advance r fromPtr q count i)
    (wrote : Wrote X base code fromPtr q count vals V i x.mem) (rs : s.Restarts x)
    (fuel : Nat) :
    s.Runs ((ins fromPtr).iterate fuel) (advance (following r len) fromPtr q count i) x
      (Result X base code fromPtr q count vals V r len) := by
  induction fuel generalizing i x with
  | zero =>
    rw [StringInstr.iterate]
    refine iter_step maps start o resume regs lt saved wrote rs ?_
      (fun _ eq post => ⟨⟨_,lt,eq.trans saved⟩,.inl ⟨rfl,post⟩⟩)
    intro d y pos small j hj prior post
    exact suspend start o regs fun b flag => ⟨⟨_,hj,prior⟩,.inr ⟨_,pos,small,post,b,flag,rfl⟩⟩
  | succ fuel ih =>
    rw [StringInstr.iterate]
    refine iter_step maps start o resume regs lt saved wrote rs ?_
      (fun _ eq post => ⟨⟨_,lt,eq.trans saved⟩,.inl ⟨rfl,post⟩⟩)
    intro d y _ small j _ prior post
    refine .bind (.done (old _) (.bind (commit start o prior ?_)))
    exact ih small rfl post (resume _ _ small rfl post)

#print axioms iter_step
#print axioms iterate

end LeanExe.X86.Memory.String
