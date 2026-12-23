module

public import DirectX86.StringStore

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i : Nat} {p v q : U64}
    {plan : StringBatch}
variable {fromPtr : Option U64} {vals ws : Words} {xs : List (DataMove 64)}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V : MachineView}

structure Pointers (gpr : Table Gpr U64) (flags : Flags) (fromPtr : Option U64) (q : U64) (count : Nat)
    (vals : Words) : Prop where
  df : flags.df = false
  cx : (gpr.get .rcx).toNat = count
  di : gpr.get .rdi = q
  si : ∀ p, fromPtr = some p → gpr.get .rsi = p
  ax : fromPtr = none → vals = fun _ => ⟨gpr.get .rax⟩

abbrev Setup (a : IntRegs) := Pointers a.gpr a.flags

abbrev Registers (r : Regs) := Pointers r.gpr r.flags

def gather (plan : StringBatch) : Option U64 → Sem (List (DataMove 64))
  | none => StringInstr.batch plan fill.fill
  | some _ => do
    if ← Sem.shows .accessesReorder then copy.copyLoaded plan .ds
    else StringInstr.batch plan (copy.copy .ds)

theorem elements_eq :
    (ins fromPtr).elements plan = (gather plan fromPtr >>= (ins fromPtr).storeAll plan) := by
  cases fromPtr with
  | none => rfl
  | some p =>
    erw [gather,bind_assoc]
    change (Sem.shows .accessesReorder >>= _) = _
    congr 1
    funext b
    cases b <;> rfl

theorem elements
    (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (mem : x.mem = V.mem) (plain : Plain x.saved.user) (rs : s.Restarts x)
    (o : Ordinary s.config r) (regs : Registers r fromPtr q count vals)
    (win : Window s r q) (fits : plan.ahead < count) :
    s.Runs ((ins fromPtr).elements plan) r x (BatchPost s X base code fromPtr q count vals V x r) := by
  have dest : ∀ i, i ≤ plan.ahead → WordAt s V.mem .write (addr q i) (ws i).toBitVec :=
    fun _ hi => maps.word range.dest (Nat.lt_of_le_of_lt hi fits) (.inr rfl)
  have get : Observes s V.mem r (Found s fromPtr q vals plan) (gather plan fromPtr) := by
    cases fromPtr with
    | none =>
      rw [regs.ax rfl]
      exact fillBatch o regs.df regs.di dest rfl
    | some p =>
      exact copyBatch o regs.df (regs.si p rfl) regs.di
        (fun _ hi => maps.word (range.src p rfl).1 (Nat.lt_of_le_of_lt hi fits) (.inl rfl))
        dest win (regs.cx.symm ▸ fits)
  rw [elements_eq]
  refine .bind (get.runs mem plain rs fun xs y found prior same => ?_)
  refine (storeAll range maps (same.trans mem) (prior ▸ plain) (unchanged rs prior same)
    fits found).mono ?_
  rintro d a z ⟨pos,le,eq,saved,out⟩
  exact ⟨pos,le,eq,saved.trans prior,out⟩

theorem showsIfStoring {c} : (ins fromPtr).showsIfStoring c = Sem.shows c := by
  cases fromPtr <;> rfl

theorem blocks : (ins fromPtr).blockSize = pure 1 := by cases fromPtr <;> rfl

theorem anyOrder :
    Observes s m r (fun _ => True) StringInstr.chooseOrder := by
  rw [StringInstr.chooseOrder]
  refine (Observes.shows _).seq fun u _ => ?_
  cases u
  · exact .pure trivial
  · exact (Observes.shows _).seq fun _ _ => .pure trivial

theorem noStep (o : Ordinary s.config r) : r.stepsInstructions = false := by
  simp only [Regs.stepsInstructions,show r.systemFlags.tf = false from o.user.noStep,Bool.false_and]

theorem choose (o : Ordinary s.config r) (pos : 0 < count) :
    Observes s m r (fun plan => plan.ahead < count)
      ((ins fromPtr).choosePlan count) := by
  rw [StringInstr.choosePlan]
  refine Observes.bind (.done (v := r) rfl rfl) ?_
  simp only [noStep o,Bool.false_eq_true,↓reduceIte,showsIfStoring,blocks]
  refine anyOrder.seq fun order _ => (Observes.shows _).seq fun redo _ => ?_
  refine Observes.bind (.pure rfl) ?_
  refine (Observes.lift upto).seq fun d le => .pure ?_
  dsimp
  split at le <;> omega

#print axioms choose
#print axioms elements

end LeanExe.X86.Memory.String
