module

public import DirectX86.PartTransfer

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i n k : Nat} {q w : U64}
    {plan : StringBatch} {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words} {xs : List (DataMove 64)}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V W : MachineView}

theorem upto_after {P : Nat → Regs → InstrState → Prop}
    (next : ∀ j, j ≤ k → P j r x) : s.Runs (Sem.anyUpTo k) r x P := by
  refine .lift ?_
  rw [Prog.anyUpTo]
  split
  · exact next _ (Nat.zero_le _)
  · exact ⟨trivial,next⟩

def Counts (s : WpEnv) (moves redone : Nat) : Prop :=
  redone ≤ moves ∧ (s.env.start.systemFlags.rf → redone < moves)

theorem uncounted {P : Nat → Regs → InstrState → Prop} (pos : 0 < xs.length)
    (done : ∀ n, Counts s xs.length n → P n r x) :
    s.Runs (StringInstr.uncounted xs) r x P := by
  rw [StringInstr.uncounted]
  split
  · exact done 0 ⟨Nat.zero_le _,fun _ => pos⟩
  · refine .bind (.done (a := s.env.start.systemFlags.rf) rfl ?_)
    refine upto_after fun j le => done j ?_
    split at le
    · exact ⟨by omega,fun _ => by omega⟩
    · rename_i no
      exact ⟨le,fun rf => False.elim (no rf)⟩

def operation : Option U64 → StringOp
  | none => .stos .counted
  | some _ => .movs .ds .counted

def ins (ptr : Option U64) := str (operation ptr)

theorem repeated : (ins fromPtr).single = false := by cases fromPtr <;> rfl

theorem kindOfStore : (ins fromPtr).storeKind = .string := by cases fromPtr <;> rfl

theorem abandoned (j : StringInstr) (plan : StringBatch) (pos : 0 < n) :
    Observes s m r (· < n) (j.abandoned plan n) := by
  rw [StringInstr.abandoned]
  split
  · exact .pure pos
  · exact .lift (Reads.mono upto (by intro d le; omega))

theorem Area.prefix (a : Area X base code fromPtr q count vals (Copy.placed ws vals n) V)
    (lt : i ≤ n) : Area X base code fromPtr q count vals
      (Copy.placed (Copy.placed ws vals n) vals i) V := by
  suffices Copy.placed (Copy.placed ws vals n) vals i = Copy.placed ws vals n by rwa [this]
  funext j
  by_cases h : j < i
  · simp [Copy.placed,h,Nat.lt_of_lt_of_le h lt]
  · simp [Copy.placed,h]

def BatchPost (s : WpEnv) (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals : Words) (V : MachineView) (x : InstrState) (r : Regs)
    (done : Nat) (u : Regs) (y : InstrState) :=
  (s.env.start.systemFlags.rf → 0 < done) ∧ done ≤ count ∧ u = r ∧ y.saved = x.saved ∧
    ∃ W : MachineView, y.mem = W.mem ∧ Outside X q count V W ∧
      ∃ after, Area X base code fromPtr q count vals (Copy.placed after vals done) W

theorem storeAll
    (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (mem : x.mem = V.mem) (plain : Plain x.saved.user) (rs : s.Restarts x)
    (fits : plan.ahead < count)
    (found : Found s fromPtr q vals plan xs) :
    s.Runs ((ins fromPtr).storeAll plan xs) r x
      (BatchPost s X base code fromPtr q count vals V x r) := by
  unfold StringInstr.storeAll
  obtain ⟨pos,limit,shape⟩ := found
  refine .bind ((abandoned (m := V.mem) _ _ pos).runs mem plain rs ?_)
  intro d y lt saved same
  let moves := xs.take (xs.length - d)
  have covered : moves.length = xs.length - d := by simp [moves]
  have someMoves : 0 < moves.length := by omega
  have enough : moves.length ≤ count := by omega
  refine .bind ((atomicity repeated).runs (same.trans mem) (saved ▸ plain) (unchanged rs saved same) ?_)
  intro a z width unchangedZ memoryZ
  have sz := unchangedZ.trans saved
  have mz := memoryZ.trans same
  rw [kindOfStore]
  refine .bind (sem_transfer width range maps (mz.trans mem) (sz ▸ plain) (unchanged rs sz mz)
    enough (shape.take _) fun W output outside w prior final => ?_)
  split
  · refine .bind (uncounted someMoves ?_)
    intro n redo
    exact ⟨fun rf => Nat.sub_pos_of_lt (redo.2 rf),Nat.le_trans (Nat.sub_le _ _) enough,
      rfl,prior.trans sz,W,final,outside,_,output.prefix (Nat.sub_le _ _)⟩
  · exact ⟨fun _ => someMoves,enough,rfl,prior.trans sz,W,final,outside,ws,output⟩

#print axioms storeAll

end LeanExe.X86.Memory.String
