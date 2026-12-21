module

public import DirectX86.BodyStep

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}


theorem Quiet.after {P : Machine → Prop} {p : IntRegs → MachineView → Prop}
    (run : Reaches X p n y.a y.v)
    (next : ∀ b w, p b w → Quiet X ⟨b,w,y.f⟩ P) : Quiet X y P := by
  intro β host
  refine Execution.Runs.bind (xs := []) (ys := []) (of_reaches run y.f) ?_
  rintro ⟨b,w,u⟩ ⟨here,eq⟩
  change u = y.f at eq
  subst u
  exact next b w here host

#print axioms Quiet.after

end LeanExe.X86.Execution.Sim
