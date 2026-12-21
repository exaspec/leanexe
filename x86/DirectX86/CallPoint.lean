module

public import DirectX86.SegmentBind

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

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}

theorem Callers.extend (trail : Callers g s origin rs calls stack) {P : Machine → Prop}
    (run : Execution.Runs X (Execution.callbackAt e.m g.image X s e.h n) P xs y) :
    Execution.Runs X (g.hostAt (cost stack + n)) P xs y := by
  refine run.mapHost ?_
  rintro _ _ _ ⟨site, f, ⟨text, instancePtr, floor, top, ⟨d, le, budget, space⟩⟩, reply⟩
  obtain ⟨base, shared, lo, hi⟩ := trail.bound
  have := trail.budget
  have := trail.stackBytes
  exact ⟨site, f, ⟨text.trans base, instancePtr.trans shared, floor.trans lo, Nat.le_trans top hi,
    ⟨cost stack + d, Nat.add_le_add_left le _, by omega, by omega⟩⟩, reply⟩

def calling (c : Context e X) (st : Store α) (i : Nat) (args : List Value)
    (l : Locals) (prog : Program) (cs : List ControlFrame) (child : Site)
    (ty : FuncType) (y : Machine) : Prop :=
  Reaches X (fun b w =>
    Entry e c.view.image X child i st args ⟨b,w,y.f⟩ ∧
    ReturnsTo c i ty child ⟨b,w,y.f⟩ l prog cs) 3 y.a y.v

theorem take_args (ok : typed args ps) (parts : l.values = args.reverse ++ rest) :
    (l.values.take ps.length).reverse = args ∧ l.values.drop ps.length = rest := by
  have len : args.reverse.length = ps.length := by simpa using ok.length
  rw [parts,← len, List.take_left,List.reverse_reverse,List.drop_left]
  exact ⟨rfl,rfl⟩

theorem Visit.good (visit : Visit c st l prog cs y) : e.good st := by
  obtain ⟨_,_,here,_⟩ := visit
  exact ⟨here.1.data.toShape,here.1.admits⟩

#print axioms Callers.extend
#print axioms take_args

end LeanExe.X86.Execution.Sim
