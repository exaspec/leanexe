module

public import DirectX86.StateSource
public import DirectX86.UpdateCall

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StateModule
open Execution Dispatch Native

structure Entries (im : Native.Image) (err add : Nat) : Prop where
  built : compile sample = .ok im
  trapAt : im.entries[15]? = some err
  touchAt : im.entries[6]? = some add
  trapCharge : charge sample im 15 = 32
  touchCharge : charge sample im 6 = 48
  trapRoom : 0 < readWord im.code (err+34) / 8
  touchRoom : 2 < readWord im.code (add+34) / 8
  trapBody : setTrapOK (bodyCode im err (stopOffset im 15)) 77 = true
  touchBody : touchOK (bodyCode im add (stopOffset im 6)) = true

variable {α : Type} {im : Native.Image} {X : Setting} {s : Site} {st : Wasm.Store α}
    {x : Machine} {h : Host α} {old delta : UInt64} {rest : List Wasm.Value} {err add : Nat}

theorem Entries.of_offsets {code : ByteArray} {es : Array Nat} {stop next : Nat}
    (built : compile sample = .ok ⟨code, es⟩)
    (t : es[15]? = some err) (a : es[6]? = some add)
    (ts : es[16]? = some stop) (as_ : es[7]? = some next)
    (tc : readWord code (err+1) = 32) (ac : readWord code (add+1) = 48)
    (tr : 0 < readWord code (err+34) / 8) (ar : 2 < readWord code (add+34) / 8)
    (tb : setTrapOK (bodyCode ⟨code, es⟩ err stop) 77 = true)
    (ab : touchOK (bodyCode ⟨code, es⟩ add next) = true) :
    Entries ⟨code, es⟩ err add := by
  refine ⟨built, t, a, ?_, ?_, tr, ar, ?_, ?_⟩
  · change readWord code (es[15]?.getD 0 + 1) = 32
    rw [t]
    exact tc
  · change readWord code (es[6]?.getD 0 + 1) = 48
    rw [a]
    exact ac
  · rw [show stopOffset ⟨code, es⟩ 15 = stop by simp [stopOffset, ts]]
    exact tb
  · rw [show stopOffset ⟨code, es⟩ 6 = next by simp [stopOffset, as_]]
    exact ab

theorem Entries.trap (e : Entries im err add) (stable : h.stable X)
    (start : Start sample im X s h 15 (counter st old rest) [] x)
    (rip : x.a.rip = pc s.code err) (enough : 32 ≤ s.budget.toNat)
    (space : 32 ≤ s.stackBytes) :
    Runs X (callback sample im X s h) (fun y =>
      Returned sample im X s h x (counter st 77 rest) 1 [] y ∧
      word X y.v (s.stackTop-8) s.returnTo) [] x := by
  rw [← e.trapCharge] at enough space
  exact setTrap_call (i := 12) (st := counter st old rest) (old := old) (rest := rest) e.built trap_decl e.trapAt
    rfl stable start rip enough space e.trapRoom e.trapBody

theorem Entries.reject (e : Entries im err add)
    (start : Start sample im X s h 15 (counter st old rest) [] x)
    (rip : x.a.rip = pc s.code err) (short : s.budget.toNat < 32) :
    Runs X (callback sample im X s h)
      (Returned sample im X s h x (counter st old rest) 4 []) [] x := by
  rw [← e.trapCharge] at short
  exact stack_failure (i := 12) (x := x) e.built trap_decl (start.atEntry e.trapAt rip)
    start.2.1 start.2.2.1 short

theorem Entries.touch (e : Entries im err add) (stable : h.stable X)
    (start : Start sample im X s h 6 (counter st old rest) [.i64 delta] x)
    (rip : x.a.rip = pc s.code add) (enough : 48 ≤ s.budget.toNat)
    (space : 48 ≤ s.stackBytes) :
    Runs X (callback sample im X s h)
      (Returned sample im X s h x (counter st (delta+old) rest) 0 [.i64 (delta+old)]) [] x := by
  rw [← e.touchCharge] at enough space
  exact touch_call (i := 3) (st := counter st old rest) (old := old) (rest := rest) e.built touch_decl e.touchAt
    rfl stable start rip enough space e.touchRoom e.touchBody

#print axioms Entries.trap
#print axioms Entries.reject
#print axioms Entries.touch

end LeanExe.X86.StateModule
