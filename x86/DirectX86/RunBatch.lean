module

public import DirectX86.StringProbe

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i k : Nat} {q : U64}
    {plan : StringBatch}
variable {fromPtr : Option U64} {vals ws : Words}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V W : MachineView}

variable {Q : Unit → Regs → InstrState → Prop} {next : Flags → Sem Unit}

theorem noCompare : (ins fromPtr).compares = false := by cases fromPtr <;> rfl

theorem afterBatch {before : Flags} {last : Prog Unit}
    (le : k ≤ count)
    (more : k < count → s.Runs (do (ins fromPtr).probeLast last; next before) r x Q)
    (stop : k = count → Q () r x) :
    s.Runs (do
      let stopped := (ins fromPtr).compares && !(ins fromPtr).continues (← Sem.regs).flags
      let ended := k == count || stopped
      Sem.when ended (Sem.fence (.buffered .endString))
      Sem.when (!ended) do
        (ins fromPtr).probeLast last
        next before) r x Q := by
  refine .bind (.done (a := r) rfl ?_)
  rw [noCompare]
  by_cases eq : k = count
  · subst k
    simp only [beq_self_eq_true,Bool.true_or,Bool.not_true]
    exact .bind (.lift ⟨trivial,stop rfl⟩)
  · simp only [Bool.false_and,beq_eq_false_iff_ne.mpr eq,Bool.false_or,Bool.not_false]
    exact .bind (.done rfl (more (by omega)))

theorem runBatch
    (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (mem : x.mem = V.mem) (plain : Plain x.saved.user) (rs : s.Restarts x)
    (o : Ordinary s.config r) (regs : Registers r fromPtr q count vals) (pos : 0 < count)
    (win : Window s r q)
    (finish : ∀ d after (W : MachineView) (y : InstrState), (s.env.start.systemFlags.rf → 0 < d) →
      d ≤ count → y.saved = x.saved → y.mem = W.mem →
      Outside X q count V W → Area X base code fromPtr q count vals (Copy.placed after vals d) W →
      (d < count → ∀ last, Reads s W.mem (· = ()) false last →
        s.Runs (do (ins fromPtr).probeLast last; next r.flags) (advance r fromPtr q count d) y Q) ∧
      (d = count → Q () (advance r fromPtr q count d) y)) :
    s.Runs ((ins fromPtr).runBatch next) r x Q := by
  rw [StringInstr.runBatch]
  refine .bind (.done (a := r) rfl (.bind (.done (remaining regs.cx)
    (.bind ((probe range maps o regs pos).runs mem plain rs ?_)))))
  intro _ t _ orig keep
  refine .bind ((choose (m := V.mem) o pos).runs (keep.trans mem) (orig ▸ plain) (unchanged rs orig keep) ?_)
  intro plan y chosen sv sm
  have saved := sv.trans orig
  have same := sm.trans keep
  refine .bind ((elements range maps (same.trans mem) (saved ▸ plain) (unchanged rs saved same)
    o regs win chosen).mono ?_)
  rintro d u z ⟨gt,le,back,prior,W,eq,outside,after,result⟩
  subst u
  have h := finish d after W z gt le (prior.trans saved) eq outside result
  refine .bind (.done rfl (.bind (.done (pointers regs) (.bind (.done
    (r' := advance r fromPtr q count d) rfl ?_)))))
  have holds : Mapped s X W := ⟨by rw [outside.kernel]; exact maps.space,maps.foot⟩
  exact afterBatch le (fun less => h.1 less _ (recheck (i := d-1) result holds o regs (by omega))) h.2

#print axioms runBatch

end LeanExe.X86.Memory.String
