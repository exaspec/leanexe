module

public import DirectX86.StringWord
public import DirectX86.Cells

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {m : Contents} {r : Regs} {i k : Nat} {p v q w : U64} {kind : AccessKind}

def copy : StringInstr := ⟨.movs .ds .counted, .b64, .b64⟩

def fill : StringInstr := ⟨.stos .counted, .b64, .b64⟩

theorem upto :
    Reads s m (· ≤ k) false (Prog.anyUpTo k) := by
  rw [Prog.anyUpTo]
  split
  · exact .done (Nat.zero_le _)
  · refine .ask (replies := fun i d => d = false ∧ i ≤ k) ?_ ?_
    · exact fun _ _ _ => ⟨trivial,fun _ more i le => more i false ⟨rfl,le⟩⟩
    · rintro i _ ⟨rfl,le⟩
      exact .done le

def str (op : StringOp) : StringInstr := ⟨op,.b64,.b64⟩

theorem pointer {op : StringOp} {g : Gpr} (df : r.flags.df = false) (reg : r.gpr.get g = p) :
    (str op).pointer g i s.env r = .ret (addr p i,r) := by
  unfold StringInstr.pointer
  refine bind_done (a := r.gpr.get g) (r' := r) ?_ ?_
  · change Prog.ret (Bits.zext 64 (r.gpr.get g),r) = _
    simp [Bits.zext]
  · refine bind_done (a := r) (r' := r) rfl ?_
    rw [df, reg, show (str op).size.bytes = 8 from (show Size.b64.bytes = 8 by decide), Nat.mul_comm]
    rfl

theorem target {op : StringOp} (o : Ordinary s.config r)
    (df : r.flags.df = false) (di : r.gpr.get .rdi = p)
    (h : WordAt s m kind (addr p i) v) :
    Observes s m r (· = block s kind (addr p i)) ((str op).target kind i) :=
  by
    unfold str
    rw [StringInstr.target]
    refine Observes.bind (.done (pointer (op := op) (i := i) (s := s) df di) rfl) ?_
    change Observes s m r (· = block s kind (addr p i)) (Sem.locate .es (Bits.zext 64 (addr p i)) Size.b64.bytes kind)
    rw [Bits.zext, BitVec.setWidth_eq, show Size.b64.bytes = 8 by decide]
    exact h.locate (seg := .es) o rfl

theorem source (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p)
    (h : WordAt s m .read (addr p i) v) :
    Observes s m r (· = block s .read (addr p i)) (copy.source .ds i) :=
  by
    rw [StringInstr.source]
    refine Observes.bind (.done (pointer (op := .movs .ds .counted) (i := i) (s := s) df si) rfl) ?_
    change Observes s m r (· = block s .read (addr p i)) (Sem.locate .ds (Bits.zext 64 (addr p i)) Size.b64.bytes .read)
    rw [Bits.zext, BitVec.setWidth_eq, show Size.b64.bytes = 8 by decide]
    exact h.locate (seg := .ds) o rfl

theorem copySource (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p)
    (h : WordAt s m .read (addr p i) v) :
    Observes s m r (· = block s .read (addr p i)) (copy.copySource .ds i) := by
  rw [StringInstr.copySource]
  refine (source o df si h).attempt ?_ ?_
  · rintro _ rfl
    exact .pure rfl
  · intro _ _ _ hit
    exact .fault hit

theorem again {α : Type} {t : Sem α} {v : α} (h : Observes s m r (· = v) t)
    {first : Sem Unit} (pre : Observes s m r (· = ()) first) :
    Observes s m r (· = v) (Sem.beforeFault t first) := by
  unfold Sem.beforeFault Sem.onFault
  refine Observes.attempt (P := (· = (v,r))) ?_ ?_ ?_
  · exact h.bind (Observes.bind (.done rfl rfl) (.pure rfl))
  · rintro _ rfl
    exact .done rfl rfl
  · intro _ _ _ hit
    exact (Reads.weaken pre (e := true) (by decide)).seq (fun _ _ => .fault hit)

theorem copyTarget (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p) (di : r.gpr.get .rdi = q)
    (a : WordAt s m .read (addr p i) v) (b : WordAt s m .write (addr q i) w) :
    Observes s m r (· = block s .write (addr q i)) (copy.copyTarget .ds i) := by
  rw [StringInstr.copyTarget]
  refine again (target (op := .movs .ds .counted) o df di b) ?_
  refine (Observes.shows _).seq fun flag _ => ?_
  cases flag
  · exact (copySource o df si a).bind (.pure rfl)
  · exact .pure rfl

#print axioms copySource
#print axioms copyTarget

end LeanExe.X86.Memory.String
