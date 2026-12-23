module

public import DirectX86.WriteResult

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

open Interval Interval.Stays Typed

variable {view : View} {a₀ b₀ : Builder} {ret : Nat}

theorem InFrame.shortResult (r : InFrame F st ws a₀.code.size y)
    (seen : Seen view (resultCopy view.frame) a₀ () b₀)
    (image : view.image = im) (small : view.frame.results.length ≤ 1)
    (vals : ExactWords ws view.frame.locals.length vs)
    (length : vs.length = view.frame.results.length)
    (space : vs.length ≤ s.count) (room : view.slots ≤ size/8) :
    Reaches X (fun b w => InFrame F st ws b₀.code.size ⟨b,w,y.f⟩ ∧ ExactVector X w s vs)
      (2*vs.length) y.a y.v := by
  subst im
  unfold resultCopy at seen
  split at seen
  · rename_i nonempty
    have one : view.frame.results.length = 1 := by
      simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff] at nonempty
      have := List.length_pos_iff.mpr nonempty
      omega
    obtain ⟨_,_,index,copy⟩ := seen.split (slot_t _) (by preserve)
    simp only [one,beq_self_eq_true,↓reduceIte] at copy index
    obtain ⟨_,_,lt,pos⟩ := index.slot
    obtain ⟨chunk,last⟩ := copy.raw
    rw [pos] at chunk last
    cases vs with
    | nil => simp only [List.length_nil] at length; omega
    | cons v vs =>
      have : vs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at length; omega)
      subst vs
      rw [last]
      refine (r.writeResult chunk (by omega) space).mono ?_
      rintro b u ⟨atPC,stored⟩
      refine ⟨atPC,?_⟩
      rintro (_|j) val found
      · cases found
        have eq := vals 0 v rfl
        rw [Nat.add_zero] at eq
        rw [eq] at stored
        exact stored
      · simp at found
  · rename_i empty
    have none : view.frame.results = [] := by simpa using empty
    rw [none] at length
    have : vs = [] := List.length_eq_zero_iff.mp length
    subst vs
    obtain ⟨_,rfl⟩ := seen.pure
    change InFrame _ _ _ _ _ ∧ ExactVector X y.v s []
    exact ⟨r,fun _ _ hit => by simp at hit⟩

def TransfersResults (_ : Allocation m im X s h x size debit stop)
    (st : Wasm.Store α)
    (vs : List Wasm.Value) (y : Machine) :=
  ∃ k, Reaches X (fun b w => Returned m im X s h x st 0 vs ⟨b,w,y.f⟩ ∧
      ExactVector X w s vs) (k+1) y.a y.v

theorem InFrame.shortExit (r : InFrame F st ws ret y)
    (out : Departures view ret stop) (image : view.image = im)
    (small : view.frame.results.length ≤ 1) (room : view.slots ≤ size/8)
    (fit : Fits ws view.frame.locals.length view.frame.results.reverse vs)
    (space : view.frame.results.length ≤ s.count) :
    TransfersResults F st vs.reverse y := by
  subst im
  obtain ⟨a,b,c,d,rfl,copy,clear,edge⟩ := out.finish
  obtain ⟨ok,vals⟩ := stack_values fit
  have len : vs.reverse.length = view.frame.results.length := by simpa using fit.length
  have cap := Nat.le_trans (Nat.le_of_eq len) space
  refine ⟨6+2*vs.reverse.length,?_⟩
  rw [show 6+2*vs.reverse.length+1 = 7+2*vs.reverse.length by omega]
  refine (r.shortResult copy rfl small vals len cap room).bind ?_
  rintro b w ⟨here,stored⟩
  exact here.leave (clear.zero edge out.exit) stored (typed.rev ok) cap

#print axioms InFrame.shortExit

end LeanExe.X86.Execution
