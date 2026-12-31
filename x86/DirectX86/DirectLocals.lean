module

public import DirectX86.VectorSlots
public import DirectX86.SourceTypes

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

open Interval Interval.Stays Wasm.Encoding.Spec

variable {a₀ b₀ : Builder} {view : Interval.View}

theorem AtWords.zero (rep : AtWords ws 0 args) (ok : Native.NumericTypes fn.locals) :
    AtWords (zeroed ws args.length fn.locals.length) 0
      (args ++ fn.locals.map Wasm.ValueType.zero) := by
  intro i val found
  rw [Nat.zero_add,zeroed]
  by_cases lo : i < args.length
  · rw [ite_eq_right (by omega)]
    rw [List.getElem?_append_left lo] at found
    simpa only [Nat.zero_add] using rep i _ found
  · rw [List.getElem?_append_right (by omega),List.getElem?_map] at found
    obtain ⟨ty,read,rfl⟩ := Option.map_eq_some_iff.mp found
    have lt := (List.getElem?_eq_some_iff.mp read).1
    rw [ite_eq_left (by omega)]
    rcases ok ty (List.mem_of_getElem? read) with rfl | rfl | rfl | rfl <;> rfl

theorem InFrame.direct (r : InFrame F st ws a₀.code.size y)
    (seen : Seen view (fillLocals fn) a₀ () b₀)
    (image : view.image = im) (selected : directFrame fn = true)
    (locals : Native.NumericTypes fn.locals)
    (src : y.a.gpr.get .rsi = s.vector)
    (inputs : VectorAt X y.v s.vector args) (arity : args.length = fn.params.length)
    (limit : args.length ≤ s.count) (fit : fn.params.length ≤ size/8)
    (room : view.slots ≤ size/8) :
    ∃ us, AtWords us 0 (args ++ fn.locals.map Wasm.ValueType.zero) ∧
      Reaches X (fun b w => InFrame F st us b₀.code.size ⟨b,w,y.f⟩)
        (2*fn.locals.length+2*args.length) y.a y.v := by
  subst im
  simp only [fillLocals,selected,↓reduceIte] at seen
  obtain ⟨_,_,head,tail⟩ := seen.split (Stays.raw_t _) (by preserve)
  obtain ⟨block,mid⟩ := head.raw
  rw [Copy.argLength,← arity] at mid
  rw [← arity] at block
  obtain ⟨arr,rep,run⟩ := r.arguments block src inputs limit (by omega)
  obtain ⟨_,_,tail,last⟩ := tail.split (by preserve) (fun _ => Stays.ret _)
  obtain ⟨_,rfl⟩ := last.pure
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at tail
  have len : ([:fn.locals.length] : Std.Legacy.Range).size = fn.locals.length := by
    simp [Std.Legacy.Range.size]
  rw [len,← arity] at tail
  change Seen view (consecutive (initZero args.length) 0 fn.locals.length) _ () _ at tail
  refine ⟨_,rep.zero locals,run.bind ?_⟩
  intro b w atPC
  rw [← mid] at atPC
  exact atPC.travel (tail.zeroes room)

#print axioms InFrame.direct

end LeanExe.X86.Execution
