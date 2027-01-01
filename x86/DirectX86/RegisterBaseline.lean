module

public import DirectX86.ProgramCall
public import DirectX86.DepthLimit
public import TestSupport.RegisterLoop.Compiled
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import TestSupport.RegisterLoop.Compiled

@[expose] public section

namespace LeanExe.X86.RegisterBaseline
open Wasm Execution RegisterLoop

set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

abbrev source := compiled.module

run_cmd Verified.Wasi.Reflect.emitValidity `affine ``compiled.module

theorem closed : source.imports = [] := by decide +kernel

theorem signature : Execution.signature source 2 = some ⟨[.i64,.i64,.i64,.i64],[.i64]⟩ := by
  decide +kernel

def charges (i : Nat) := [112,160,208][i]?.getD 0

theorem graph : Depth.inspect source charges charges 128 = true := by decide +kernel

open Native.Object.Info _root_.X86.Demo

theorem entry_charge {im : Native.Image} (cost : Depth.costs source im charges = true) :
    charge source im 2 = 208 := by
  have h := List.all_eq_true.mp cost 2 (by decide +kernel)
  simpa [closed,charges] using h

theorem cost_eq {im : Native.Image} (cost : Depth.costs source im charges = true)
    {st t args xs out} {n : Nat} (p : Peak source im Host.empty 2 st args n xs t out) :
    n = 208 := by
  have entry := entry_charge cost
  obtain ⟨lo,hi⟩ := (Depth.of_checks graph cost).peak_bounds (by decide +kernel)
    (by decide +kernel) p
  exact Nat.le_antisymm hi (entry ▸ lo)

def Computes (im : Native.Image) (c : Contents) : Prop :=
  functionIndex c.exports "repeatAffine".toUTF8.data.toList = some 2 ∧
  ∀ seed n a d : UInt64, ∃ f, c.functions[2]? = some f ∧ im.entries[2]? = some f.entry ∧
    Direct source im 2 f.entry (initial source ()) [.i64 seed,.i64 n,.i64 a,.i64 d] 208 (initial source ())
      [.i64 (repeatAffine seed n a d)] ∧
    ∀ {X : Setting} {s : Site} {x : Machine},
      Caller source im X s Host.empty () [.i64 seed,.i64 n,.i64 a,.i64 d] x → 4 ≤ s.count →
      (208 ≤ s.budget.toNat → 208 ≤ s.stackBytes →
        ClosedRun X x (c.enter s f x) (Returned source im X s Host.empty
          (c.enter s f x) (initial source ()) 0 [.i64 (repeatAffine seed n a d)])) ∧
      (s.budget.toNat < 208 →
        ClosedRun X x (c.enter s f x) (Returned source im X s Host.empty
          (c.enter s f x) (initial source ()) 4 []))

theorem computes {im : Native.Image} {c : Contents} (p : Native.Object.Info.Program source im c)
    (cost : Depth.costs source im charges = true) :
    Computes im c := by
  refine ⟨(p.lookup closed RegisterLoop.exported).1,?_⟩
  intro seed n a d
  obtain ⟨_,f,peak,t,vs,row,entry,⟨rfl,rfl⟩,call,run⟩ :=
    p.verified (args := [.i64 seed,.i64 n,.i64 a,.i64 d]) closed RegisterLoop.exported signature ⟨trivial,trivial,trivial,trivial,trivial⟩
      (RegisterLoop.call Host.empty.env (initial source ()) seed n a d)
  cases cost_eq cost call.1
  refine ⟨f,row,entry,call,?_⟩
  intro X s machine caller space
  have both := run caller space
  rw [entry_charge cost] at both
  exact both

#print axioms entry_charge
#print axioms cost_eq
#print axioms computes
#print axioms affine.validity
#print axioms signature

end LeanExe.X86.RegisterBaseline
