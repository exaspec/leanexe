module

public import DirectX86.RunBatch
public import DirectX86.StringRange

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {r : Regs} {i k : Nat} {q : U64}
variable {fromPtr : Option U64} {vals : Words}

open _root_.X86.Demo Dispatch
variable {count : Nat}
variable {len : Nat} {Q : Unit → Regs → InstrState → Prop} {before : Flags}

def following (r : Regs) (len : Nat) := {r with user := fetched r.user len}

def withRf (r : Regs) (rf : Bool) := {r with systemFlags.rf := rf}

theorem shadow (o : Ordinary s.config r) : r.interruptShadow = .none :=
  congrArg HiddenRegs.interruptShadow o.hidden

theorem unfinished {u : Regs} (start : s.env.start = r) (o : Ordinary s.config r) :
    Sem.unfinishedShadow s.env u = .ret (.none,u) := by
  rw [Sem.unfinishedShadow]
  refine bind_done (a := s.env.start) rfl ?_
  rw [start,shadow o]
  rfl

theorem old (fromPtr : Option U64) :
    (ins fromPtr).mayShowOldFlags before s.env r = .ret ((),r) := by
  cases fromPtr <;> rfl

theorem still (o : Ordinary s.config r) (gs hs : Table Gpr U64) :
    PrivilegedUnchanged {r with gpr := gs} {r with gpr := hs} :=
  ⟨rfl,⟨o.hidden,.same _⟩,⟨rfl,rfl,o.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem commit (start : s.env.start = r) (o : Ordinary s.config r)
    (saved : x.saved = advance r fromPtr q count i)
    (k' : Q () (advance (following r len) fromPtr q count k)
      {x with saved := advance r fromPtr q count k}) :
    s.Runs Sem.commitProgress (advance (following r len) fromPtr q count k) x Q := by
  rw [Sem.commitProgress]
  refine .bind (.done rfl (.bind (.done (unfinished start o) ?_)))
  have eq : {advance (following r len) fromPtr q count k with
      rip := x.saved.rip, interruptShadow := .none, systemFlags.rf := x.saved.systemFlags.rf} =
      advance r fromPtr q count k := by
    rw [saved,← shadow o]
    rfl
  refine .lift ⟨?_,?_⟩
  · change PrivilegedUnchanged x.saved {advance (following r len) fromPtr q count k with
      rip := x.saved.rip, interruptShadow := .none, systemFlags.rf := x.saved.systemFlags.rf}
    rw [eq,saved]
    exact still o _ _
  · rw [← eq] at k'
    exact k'

theorem restarting {rf : Bool} (start : s.env.start = r) (o : Ordinary s.config r) :
    Sem.restart s.env (withRf (advance (following r len) fromPtr q count k) rf) =
      .ret ((),withRf (advance r fromPtr q count k) rf) := by
  rw [Sem.restart]
  refine bind_done (a := s.env.start) rfl (bind_done (unfinished start o) ?_)
  rw [start,← shadow o]
  rfl

theorem suspendInstruction {rf : Bool} (start : s.env.start = r) (o : Ordinary s.config r)
    (finish : ∀ b, (rf → b = true) → Q () (withRf (advance r fromPtr q count k) b) x) :
    s.Runs Sem.suspendInstruction (withRf (advance (following r len) fromPtr q count k) rf) x Q := by
  rw [Sem.suspendInstruction]
  refine .bind (.done rfl (.bind (.lift ⟨trivial,fun b _ => ?_⟩)))
  refine .bind (.when (fun _ => ?_) fun _ => ?_)
  · exact .done rfl (.done (restarting (rf := true) start o) (finish true (fun _ => rfl)))
  · exact .done (restarting start o) (finish rf id)

theorem stalled (start : s.env.start = r) (regs : Registers r fromPtr q count vals) :
    ∃ b, (ins fromPtr).stalled s.env (advance (following r len) fromPtr q count k) =
      .ret (b,advance (following r len) fromPtr q count k) ∧ (k = 0 → b = true) := by
  refine ⟨_,rfl,?_⟩
  intro eq
  subst k
  have reg' : Registers (following r len) fromPtr q count vals := {regs with}
  rw [reg'.same,start]
  exact beq_self_eq_true _

theorem suspend (start : s.env.start = r) (o : Ordinary s.config r)
    (regs : Registers r fromPtr q count vals)
    (finish : ∀ b, (k = 0 → b = true) → Q () (withRf (advance r fromPtr q count k) b) x) :
    s.Runs ((ins fromPtr).suspend before) (advance (following r len) fromPtr q count k) x Q := by
  rw [StringInstr.suspend]
  obtain ⟨b,eq,yes⟩ := stalled (len := len) (k := k) start regs
  refine .bind (.done (old _) (.bind (.done eq (.bind (.when (fun _ => ?_) fun _ => ?_)))))
  · exact .done rfl (suspendInstruction (rf := true) start o (fun d h => finish d (fun _ => h rfl)))
  · rename_i no
    exact suspendInstruction (rf := false) start o fun d _ =>
      finish d fun h => False.elim (Bool.false_ne_true (no.symm.trans (yes h)))

#print axioms commit
#print axioms suspend

end LeanExe.X86.Memory.String
