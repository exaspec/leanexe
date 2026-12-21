module

public import DirectX86.ProgramCall
public import DirectX86.DepthLimit
public import Library.Numerics.Arithmetic.Gcd.Compiled
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import Library.Numerics.Arithmetic.Gcd.Compiled

@[expose] public section

namespace LeanExe.X86.Gcd
open Wasm Execution Library.Numerics.Arithmetic.Gcd

set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

abbrev source := compiled.module

run_cmd Verified.Wasi.Reflect.emitValidity `euclid ``compiled.module

theorem closed : source.imports = [] := by decide +kernel

theorem signature : Execution.signature source 2 = some ⟨[.i64,.i64],[.i64]⟩ := by
  decide +kernel

def charges (i : Nat) := [112,160,224][i]?.getD 0

theorem graph : Depth.inspect source charges charges 128 = true := by decide +kernel

open Native.Object.Info _root_.X86.Demo

theorem entry_charge {im : Native.Image} (cost : Depth.costs source im charges = true) :
    charge source im 2 = 224 := by
  have h := List.all_eq_true.mp cost 2 (by decide +kernel)
  simpa [closed,charges] using h

theorem cost_eq {im : Native.Image} (cost : Depth.costs source im charges = true)
    {st t args xs out} {n : Nat} (p : Peak source im Host.empty 2 st args n xs t out) :
    n = 224 := by
  have entry := entry_charge cost
  obtain ⟨lo,hi⟩ := (Depth.of_checks graph cost).peak_bounds (by decide +kernel)
    (by decide +kernel) p
  exact Nat.le_antisymm hi (entry ▸ lo)

def Computes (im : Native.Image) (c : Contents) : Prop :=
  functionIndex c.exports "gcd".toUTF8.data.toList = some 2 ∧
  ∀ a b : UInt64, ∃ f, c.functions[2]? = some f ∧ im.entries[2]? = some f.entry ∧
    Direct source im 2 f.entry (initial source ()) [.i64 a,.i64 b] 224 (initial source ())
      [.i64 (UInt64.ofNat (Nat.gcd a.toNat b.toNat))] ∧
    ∀ {X : Setting} {s : Site} {x : Machine},
      Caller source im X s Host.empty () [.i64 a,.i64 b] x → 2 ≤ s.count →
      (224 ≤ s.budget.toNat → 224 ≤ s.stackBytes →
        ClosedRun X x (c.enter s f x) (Returned source im X s Host.empty
          (c.enter s f x) (initial source ()) 0 [.i64 (UInt64.ofNat (Nat.gcd a.toNat b.toNat))])) ∧
      (s.budget.toNat < 224 →
        ClosedRun X x (c.enter s f x) (Returned source im X s Host.empty
          (c.enter s f x) (initial source ()) 4 []))

theorem computes {im : Native.Image} {c : Contents} (p : Native.Object.Info.Program source im c)
    (cost : Depth.costs source im charges = true) :
    Computes im c := by
  refine ⟨(p.lookup closed gcd_export).1,?_⟩
  intro a b
  obtain ⟨_,f,n,t,vs,row,entry,⟨rfl,rfl⟩,call,run⟩ :=
    p.verified (args := [.i64 a,.i64 b]) closed gcd_export signature ⟨trivial,trivial,trivial⟩
      (gcd_call Host.empty.env (initial source ()) a b)
  cases cost_eq cost call.1
  refine ⟨f,row,entry,call,?_⟩
  intro X s x caller space
  have both := run caller space
  rw [entry_charge cost] at both
  exact both

#print axioms entry_charge
#print axioms cost_eq
#print axioms computes
#print axioms euclid.validity
#print axioms signature

end LeanExe.X86.Gcd
