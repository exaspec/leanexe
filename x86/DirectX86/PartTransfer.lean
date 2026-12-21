module

public import DirectX86.PartMove

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {k : Nat} {q : U64}
    {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words} {xs : List (DataMove 64)}
variable {ps : List MovePart} {buf : List U64}
open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V W : MachineView}
variable {atom : Atomicity} {cpu : CpuModel} {d : DataMove 64}

variable {order : _root_.X86.MoveOrder} {Q : Unit → InstrState → Prop}

def Sequential (s : WpEnv) (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64)
    (q : U64) (count : Nat) (vals ws : Words) (V : MachineView) (buf : List U64)
    (endIndex : Nat) (parts : List (List MovePart)) :=
  Allowed s parts.flatten ∧ ∃ W : MachineView, (parts.flatten.foldl serve ⟨V.mem,buf⟩).mem = W.mem ∧
    Outside X q count V W ∧ Area X base code fromPtr q count vals (Copy.placed ws vals endIndex) W

theorem sequential (width : Width atom)
    (range : Area X base code fromPtr q count vals (Copy.placed ws vals k) V) (maps : Mapped s X V)
    (fits : k+xs.length ≤ count) (length : k+xs.length ≤ buf.length)
    (init : ∀ j (lt : j < xs.length), Matches s fromPtr q vals (k+j) xs[j] ∧
      value buf (k+j) = Physical.known xs[j].src) :
    Reads s m (Sequential s X base code fromPtr q count vals ws V buf (k+xs.length))
      false (Prog.mapM (fun t => Physical.parts cpu atom t.1 t.2) (xs.zipIdx k)) := by
  induction xs generalizing k V buf with
  | nil =>
    refine .done ⟨fun _ h => False.elim (List.not_mem_nil h),V,rfl,.refl,range⟩
  | cons d ds ih =>
    rw [List.length_cons] at fits length
    have lt : k < count := by omega
    have ready := init 0 (by simp)
    rw [List.zipIdx_cons,Prog.mapM]
    refine (move_parts (d := d) width range maps ready.1 lt (by omega : k < buf.length)
      ready.2).seq fun ps first => ?_
    have after := range.update lt (vals k)
    rw [Copy.placed_step] at after
    refine (ih (buf := buf.set k (vals k).toBitVec) after ⟨maps.space,maps.foot⟩ (by omega)
      (by rw [List.length_set]; omega) ?_).seq ?_
    · intro j hj
      have rest := init (j+1) (by simpa)
      rw [different (by omega : k ≠ k+1+j),show k+1+j = k+(j+1) by omega]
      exact rest
    · rintro ts ⟨allowed,W,mem,out,area⟩
      refine .done ⟨?_,W,?_,(range.dest.outside lt _).trans out,?_⟩
      · intro a ha
        rcases List.mem_append.mp (show a ∈ ps ++ ts.flatten from ha) with h|h
        · exact first.1 a h
        · exact allowed a h
      · rw [List.flatten_cons,List.foldl_append,first.2]
        exact mem
      · rw [List.length_cons,show k + (ds.length + 1) = k+1+ds.length by omega]
        exact area

theorem parts_all (width : Width atom)
    (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (limit : xs.length ≤ count) (shape : MatchesAll s fromPtr q vals xs) :
    Reads s m (Sequential s X base code fromPtr q count vals ws V
      (xs.map (Physical.known ·.src)) xs.length)
      false (Prog.mapM (fun t => Physical.parts cpu atom t.1 t.2) xs.zipIdx) := by
  have empty : Copy.placed ws vals 0 = ws := by funext j; simp [Copy.placed]
  have start : Area X base code fromPtr q count vals (Copy.placed ws vals 0) V := empty.symm ▸ range
  refine (sequential (xs := xs) (buf := xs.map (Physical.known ·.src)) width start maps (by simpa) (by simp) ?_).mono ?_
  · intro j hj
    rw [Nat.zero_add]
    exact ⟨shape j hj,by simp [value,List.getD_eq_getElem?_getD,hj]⟩
  · intro _ h
    rwa [Nat.zero_add] at h

theorem unchanged {y : InstrState} (rs : s.Restarts x) (saved : y.saved = x.saved)
    (same : y.mem = x.mem) : s.Restarts y := by
  intro la acc reason found
  have e : {y with delayed := true} = {x with delayed := true} := by simp [saved,same]
  rw [e]
  exact rs _ _ _ found

theorem transfer (width : Width atom)
    (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (mem : x.mem = V.mem) (plain : Plain x.saved.user) (rs : s.Restarts x)
    (limit : xs.length ≤ count) (shape : MatchesAll s fromPtr q vals xs)
    (finish : ∀ W, Area X base code fromPtr q count vals (Copy.placed ws vals xs.length) W →
      Outside X q count V W → ∀ y : InstrState, y.saved = x.saved → y.mem = W.mem → Q () y) :
    s.Wp (Physical.transfer s.env.cpu atom .string order xs) x Q := by
  rw [Physical.transfer,Physical.schedule,bind_assoc]
  refine .bind ((parts_all width range maps limit shape).wp mem plain rs (by simp) ?_)
  rintro parts y ⟨safe,W,done,outside,result⟩ saved eq
  refine reordered safe (saved ▸ plain) (unchanged rs saved eq) ?_
  intro z back final
  rw [eq,mem,done] at final
  exact finish W result outside z (back.trans saved) final

theorem sem_transfer (width : Width atom) {post : Unit → Regs → InstrState → Prop}
    (range : Area X base code fromPtr q count vals ws V) (maps : Mapped s X V)
    (mem : x.mem = V.mem) (plain : Plain x.saved.user) (rs : s.Restarts x)
    (limit : xs.length ≤ count) (shape : MatchesAll s fromPtr q vals xs)
    (finish : ∀ W, Area X base code fromPtr q count vals (Copy.placed ws vals xs.length) W →
      Outside X q count V W → ∀ y : InstrState, y.saved = x.saved → y.mem = W.mem → post () r y) :
    s.Runs (Sem.transfer atom .string order xs) r x post :=
  .bind (.done rfl (.lift (transfer width range maps mem plain rs limit shape finish)))

#print axioms parts_all
#print axioms sem_transfer

end LeanExe.X86.Memory.String
