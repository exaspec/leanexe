module

public import DirectX86.StringRun
public import DirectX86.MachineCycle

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i : Nat} {v q : U64}
    {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words}
variable {us : Words}
open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V W : MachineView}
variable {len : Nat}
open Execution
variable {z t : Machine} {a : IntRegs} {ip : U64}

def Ready (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals : Words) (z t : Machine) :=
  t.a = z.a ∧ t.f = z.f ∧ Outside X q count z.v t.v ∧
    ∃ ws, Area X base code fromPtr q count vals ws t.v

def Reached (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals : Words) (z : Machine) (ip : U64) (t : Machine) :=
  ∃ i, 0 < i ∧ i ≤ count ∧ t.a.rip = (if i = count then ip else z.a.rip) ∧
    t.a.gpr = afterGpr z.a.gpr fromPtr q count i ∧ t.a.flags = z.a.flags ∧ t.f = z.f ∧
    Outside X q count z.v t.v ∧ ∃ ws, Area X base code fromPtr q count vals (Copy.placed ws vals i) t.v

theorem Wrote.recover (h : Wrote X base code fromPtr q count vals W i m)
    (out : Outside X q count V W) :
    Outside X q count V {W with mem := m} ∧
    ∃ ws, Area X base code fromPtr q count vals (Copy.placed ws vals i) {W with mem := m} := by
  obtain ⟨U,rfl,keep,ok⟩ := h
  have eq : {W with mem := U.mem} = U := by rw [← keep.kernel,← keep.trace]
  rw [eq]
  exact ⟨out.trans keep,ok⟩

theorem Wrote.ready (h : Wrote X base code fromPtr q count vals t.v 0 m)
    (out : Outside X q count z.v t.v)
    {u : Regs} (regs : agrees z.a z.f u.user) {y : InstrState} (mem : y.mem = m) :
    Ready X base code fromPtr q count vals z (viewAfter t u y) := by
  obtain ⟨keep,ws,ok⟩ := h.recover out
  subst m
  exact ⟨regs.1,regs.2,keep,_,ok⟩

theorem counted (h : Registers r fromPtr q count vals) (pos : 0 < i) (lt : i < count) :
    Counted r (advance r fromPtr q count i) := by
  refine ⟨rfl,?_⟩
  rw [(h.advance i).cx,h.cx]
  omega

theorem progress (o : Ordinary X.config r)
    (h : Registers r fromPtr q count vals) (pos : 0 < i) (lt : i < count) :
    Progress X r (advance r fromPtr q count i) :=
  ⟨⟨{o.user with},o.system,o.hidden⟩,
    ⟨rfl,⟨o.hidden,.same _⟩,⟨rfl,rfl,o.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,counted h pos lt⟩

theorem canRestart (o : Ordinary X.config r)
    (regs : Registers r fromPtr q count vals) (same : agrees z.a z.f r.user)
    (out : Outside X q count z.v t.v)
    (resume : Restorable s X t (Ready X base code fromPtr q count vals z)
      (Reached X base code fromPtr q count vals z ip) r) :
    CanRestart s X base code fromPtr q count vals t.v r := by
  intro i y lt saved wrote
  apply resume
  unfold Resumes
  rw [saved]
  by_cases zero : i = 0
  · subst i
    rw [regs.same]
    exact .inl ⟨rfl,wrote.ready out same rfl⟩
  · refine .inr ⟨progress o regs (by omega) lt, i,by omega,by omega,?_,?_,?_,?_,wrote.recover out⟩
    all_goals simp only [ite_eq_right (Nat.ne_of_lt lt),← same.1,← same.2]; rfl

theorem after (o : Ordinary X.config r)
    (regs : Registers r fromPtr q count vals) (same : agrees z.a z.f r.user)
    (out : Outside X q count z.v t.v)
    (pos : 0 < count) (next : z.a.rip + Bits.ofNat 64 len = ip)
    {u : Regs} (h : Result X base code fromPtr q count vals t.v r len () u x) :
    After X t (Ready X base code fromPtr q count vals z)
      (Reached X base code fromPtr q count vals z ip) r u x := by
  have prior : x.saved = r ∨ Progress X r x.saved := by
    obtain ⟨i,lt,eq⟩ := h.1
    rw [eq]
    cases i with
    | zero => exact .inl regs.same
    | succ => exact .inr (progress o regs (by omega) lt)
  refine ⟨prior,h.ordinary o,?_⟩
  obtain ⟨_,_,saved⟩ := h.1
  rw [saved]
  rcases h.2 with ⟨rfl,wrote⟩|⟨i,gt,lt,wrote,b,rf,rfl⟩
  · refine ⟨⟨rfl,⟨o.hidden,.same _⟩,⟨rfl,rfl,o.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,
      .inl ⟨.inl rfl,count,pos,Nat.le_refl _,?_,?_,?_,?_,wrote.recover out⟩⟩
    all_goals simp only [← next,← same.1,← same.2]; rfl
  · refine ⟨⟨rfl,⟨o.hidden,.same _⟩,⟨rfl,rfl,o.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,?_⟩
    by_cases zero : i = 0
    · subst i
      have off : r.systemFlags.rf = false := Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl _ (gt h)
      rw [regs.same,rf rfl]
      exact .inr ⟨⟨off,rfl⟩,wrote.ready out same rfl⟩
    · refine .inl ⟨.inr (counted regs (by omega) lt),i,by omega,by omega,?_,?_,?_,?_,wrote.recover out⟩
      all_goals simp only [ite_eq_right (Nat.ne_of_lt lt),← same.1,← same.2]; rfl

theorem instruction {off : Nat} (enc : Encoded code off len (.string (ins fromPtr)))
    (rip : z.a.rip = pc base off)
    (area : Area X base code fromPtr q count vals ws z.v)
    (setup : Setup z.a fromPtr q count vals) (pos : 0 < count) :
    Execution.Instruction X z (Reached X base code fromPtr q count vals z (pc base (off+len))) := by
  refine ⟨Ready X base code fromPtr q count vals z,⟨rfl,rfl,.refl,ws,area⟩,?_⟩
  rintro t ⟨regs,vec,out,us,words⟩
  have decodes cpu : Decodes cpu ((code.drop off).take len) (.string (ins fromPtr)) :=
    fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) enc.2
  have fetch : Linux.Fetches (fun _ _ _ => true) X.config X.footprint t.a t.v
      ((code.drop off).take len) (.string (ins fromPtr)) (pc base (off+len)) := by
    rw [regs]
    unfold pc
    rw [← Nat.add_assoc]
    exact .inCode words.dest.text off len rip enc.1 words.dest.low decodes (fun _ _ _ => rfl)
  refine ⟨_,_,_,fetch,?_⟩
  intro fault j r s o same rs resume
  rw [regs,vec] at same
  have args : Registers r fromPtr q count vals := by
    change Setup (intRegs r.user) fromPtr q count vals
    rwa [same.1]
  have allowed := canRestart o args same out resume
  have run := execute (s := s) (len := ((code.drop off).take len).length) ⟨rfl,rfl⟩ words
    rfl o args allowed pos rs
  exact run.mono fun _ _ _ h => after o args same out pos (by rw [← regs]; exact fetch.next) h

#print axioms instruction

end LeanExe.X86.Memory.String
