module

public import DirectX86.AccessRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Stays
variable {a b : Builder} {v : View} {base : Nat} {ts rs : Stack}
    {d : UInt32} {width : UInt8} {writing : Bool} {m : Module}

def memoryType (n : UInt8) : ValueType := if n == 8 then .i64 else .i32

theorem Seen.memory (h : Seen v (Native.memoryOp m v.frame base ts d width writing) a rs b) :
    ∃ tail, ts = (if writing then [memoryType width,.i32] else [.i32]) ++ tail ∧
      base ≤ tail.length ∧ rs = (if writing then tail else memoryType width::tail) ∧
      Seen v (Native.access v.frame (v.frame.locals.length+tail.length) d width writing) a () b := by
  simp only [Native.memoryOp] at h
  split at h
  · have := h.run
    contradiction
  · obtain ⟨tail,_,consume,rest⟩ := h.split (consume_t _ _ _)
      (fun _ => Stays.bind (access_t _ _ _ _ _) (fun _ => ret _))
    obtain ⟨eq,level,rfl⟩ := consume.consume
    obtain ⟨_,_,op,last⟩ := rest.split (access_t _ _ _ _ _) (fun _ => ret _)
    obtain ⟨rfl,rfl⟩ := last.pure
    exact ⟨tail,eq,level,rfl,op⟩

#print axioms Seen.memory

end LeanExe.X86.Native.Interval
