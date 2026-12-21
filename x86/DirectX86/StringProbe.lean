module

public import DirectX86.StringAdvance

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {m : Contents} {r : Regs} {i : Nat} {p v q w : U64}
variable {fromPtr : Option U64} {vals ws : Words}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V : MachineView}
variable {before : Flags}

theorem writable {op : StringOp} (o : Ordinary s.config r)
    (df : r.flags.df = false) (di : r.gpr.get .rdi = q)
    (b : WordAt s m .write (addr q 0) w) :
    Observes s m r (fun _ => True) (str op).writable := by
  rw [StringInstr.writable]
  refine (target (op := op) o df di b).attempt ?_ ?_
  · exact fun _ _ => .pure trivial
  · exact fun _ _ _ _ => .done ⟨trivial,rfl⟩

theorem probe (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (o : Ordinary s.config r) (regs : Registers r fromPtr q count vals) (pos : 0 < count) :
    Observes s V.mem r (· = ()) (ins fromPtr).probeNext := by
  have check := writable (op := operation fromPtr) o regs.df regs.di
    (maps.word range.dest pos (.inr rfl))
  have read := target (op := operation fromPtr) o regs.df regs.di
    (maps.word range.dest pos (.inl rfl))
  rw [StringInstr.probeNext,showsIfStoring]
  refine (Observes.shows _).seq fun flag _ => ?_
  cases flag
  · exact .pure rfl
  · refine check.seq fun before _ => read.attempt ?_ ?_
    · exact fun _ _ => .pure rfl
    · intro la acc cause hit
      refine (Reads.weaken check (e := true) (by decide)).seq ?_
      rintro ⟨u,v⟩ ⟨_,rfl⟩
      cases before <;> cases u <;> first | exact .done ⟨rfl,rfl⟩ | exact .fault hit

theorem recheck (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (o : Ordinary s.config r) (regs : Registers r fromPtr q count vals) (lt : i < count) :
    Reads s V.mem (· = ()) false (detached s r ((ins fromPtr).recheck i)) := by
  have tgt := target (op := operation fromPtr) o regs.df regs.di
    (maps.word range.dest lt (.inr rfl))
  apply Observes.detach
  cases fromPtr with
  | none => exact tgt.bind (.pure rfl)
  | some p =>
    have src := source o regs.df (regs.si p rfl)
      (maps.word (range.src p rfl).1 lt (.inl rfl))
    exact (src.parallel tgt).bind (.pure rfl)

#print axioms probe
#print axioms recheck

end LeanExe.X86.Memory.String
