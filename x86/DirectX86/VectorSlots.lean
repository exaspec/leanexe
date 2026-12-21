module

public import DirectX86.FrameTravel
public import DirectX86.ArgumentCopies
public import DirectX86.ArgumentArea

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

theorem Placed.args_low (place : Placed s m im) :
    s.vector.toNat + 8*s.count < 2^47 :=
  place.low s.args (.tail _ (.tail _ List.mem_cons_self))

theorem Placed.args_aligned (place : Placed s m im) (nonempty : 0 < s.count) :
    s.vector.toNat % 8 = 0 :=
  place.aligned s.args (.tail _ List.mem_cons_self) (by dsimp [Site.args]; omega)

theorem Backing.arguments (r : Backing F v) :
    ∃ arr, 0 < s.count → Cells X s.code (Interval.text im) s.vector s.count arr v := by
  have all : ∀ i, ∃ val, i < s.count → word X v (s.vector.toNat + 8*i) val := by
    intro i
    by_cases yes : i < s.count
    · obtain ⟨u,atI⟩ := r.vector i yes
      exact ⟨u,fun _ => atI⟩
    · exact ⟨0,fun bad => (yes bad).elim⟩
  obtain ⟨ws,ok⟩ := Classical.axiomOfChoice all
  refine ⟨fun j => UInt64.ofBitVec (ws j),fun pos =>
    ⟨r.apart,?_,F.placed.args_aligned pos,F.placed.args_low,r.code,?_⟩⟩
  · rw [Interval.text_size]
    exact F.placed.afterCode s.args (.tail _ List.mem_cons_self) (by dsimp [Site.args]; omega)
  · intro i lt
    have low : BitVec.toNat s.vector + 8*s.count < 2^47 := F.placed.args_low
    have eq : (addr s.vector i).toNat = s.vector.toNat + 8*i := by
      simp [addr,disp,Bits.ofNat,Bits.toNat,BitVec.toNat_add]
      omega
    rw [eq]
    exact ok i lt

theorem Allocation.apart (F : Allocation m im X s h x size debit stop) (pos : 0 < s.count) :
    s.vector.toNat + 8*s.count ≤ F.layout.bp.toNat ∨
    F.layout.bp.toNat + 8*(size/8) ≤ s.vector.toNat := by
  have sep := F.placed.stack (r := s.args) (by simp)
  have := F.layout.top
  have := F.layout.base
  have := F.layout.bottom
  simp only [Region.apart,Site.stack,Site.args] at sep
  omega

theorem vector_words (src : 0 < s.count → Cells X s.code (Interval.text im) s.vector s.count ws v)
    (inputs : VectorAt X v s.vector args) (limit : args.length ≤ s.count) :
    AtWords ws 0 args := by
  intro i val found
  have := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨u,rep,read⟩ := inputs.2 _ _ found
  rwa [Nat.zero_add,read_word (cell_word (src (by omega)) (by omega)) read]

theorem InFrame.arguments (r : InFrame F st ws p y)
    (code : Interval.Slice im p (argumentsBytes args.length))
    (src : y.a.gpr.get .rsi = s.vector)
    (inputs : VectorAt X y.v s.vector args) (limit : args.length ≤ s.count)
    (fit : args.length ≤ size/8) :
    ∃ us, AtWords us 0 args ∧
      Reaches X (fun b w => InFrame F st us (p+15*args.length) ⟨b,w,y.f⟩)
        (2*args.length) y.a y.v := by
  obtain ⟨arr,vec⟩ := r.1.backing.arguments
  have reps := vector_words vec inputs limit
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have := frame.accounts
  have := frame.bounded
  refine ⟨Copy.placed ws arr args.length,?_,?_⟩
  · intro i val found
    have lt := (List.getElem?_eq_some_iff.mp found).1
    simpa [Copy.placed,lt] using reps i val found
  · refine (code.arguments (by omega) fit limit (fun _ => vec (by omega))
      (fun _ => F.apart (by omega)) r.slots src).mono ?_
    rintro b w ⟨⟨rip,sp,cells⟩,kept,df,change⟩
    exact ⟨r.1.scratch change cells sp (kept _ (by decide) (by decide))
      (kept _ (by decide) (by decide)) kept.retains df r.1.fp,rip⟩

#print axioms InFrame.arguments

end LeanExe.X86.Execution
