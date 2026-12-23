module

public import DirectX86.ChoiceRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {v : View} {op : Scalar} {base : Nat} {ts rs : Stack} {a b : Builder}
open Stays

theorem Seen.numeric (seen : Seen v (Native.numeric v.frame base ts op) a rs b)
    (ok : ScalarOK op) :
    ∃ tail p q r,
      ts = (if op.binary then [op.arg,op.arg] else [op.arg]) ++ tail ∧
      base ≤ tail.length ∧ rs = op.result :: tail ∧
      Seen v (Native.loadA (v.frame.locals.length+tail.length)) a () p ∧
      Seen v (if op.binary then Native.loadC (v.frame.locals.length+tail.length+1) else Pure.pure ()) p () q ∧
      Seen v op.emit q () r ∧ Seen v (Native.saveA (v.frame.locals.length+tail.length)) r () b := by
  unfold Native.numeric at seen
  unfold ScalarOK at ok
  obtain ⟨tail,_,consume,rest⟩ := seen.split (consume_t _ _ _) (by preserve)
  obtain ⟨eq,level,rfl⟩ := consume.consume
  obtain ⟨_,mid,read,rest⟩ := rest.split (loadA_t _) (by preserve)
  have step : ∃ q, Seen v (if op.binary then Native.loadC (v.frame.locals.length+tail.length+1)
      else Pure.pure ()) mid () q ∧
      Seen v (do
        op.emit
        Native.saveA (v.frame.locals.length+tail.length)
        Pure.pure (op.result::tail)) q rs b := by
    split <;> rename_i test
    · simp only [ite_eq_left test] at rest
      obtain ⟨_,_,load,last⟩ := rest.split (loadC_t _) (by preserve)
      exact ⟨_,load,last⟩
    · simp only [ite_eq_right test] at rest
      exact ⟨_,⟨rfl,rest.past,rest.free,read.suffix,read.fits⟩,rest⟩
  obtain ⟨_,second,rest⟩ := step
  obtain ⟨_,_,emit,rest⟩ := rest.split ok (by preserve)
  obtain ⟨_,_,save,last⟩ := rest.split (saveA_t _) (fun _ => ret _)
  obtain ⟨rfl,rfl⟩ := last.pure
  exact ⟨tail,_,_,_,eq,level,rfl,read,second,emit,save⟩

#print axioms Seen.numeric

end LeanExe.X86.Native.Interval
