module

public import DirectX86.TickCompile
public import DirectX86.TickSource
public import DirectX86.GuestPath

@[expose] public section

namespace LeanExe.X86.Tick
open Wasm Wasm.SmallStep Execution

open Native.Object.Info _root_.X86.Demo

variable {im : Native.Image} {c : Contents} {X : Setting} {s : Site} {x : Machine}

def Called (im : Native.Image) (c : Contents) (s : Site) (x : Machine)
    (name : String) (i : Nat) (P : Machine → Prop) :=
  functionIndex c.exports name.toUTF8.data.toList = some i ∧
  (∀ n, Wasm.run n sample i init [] host.env = .OutOfFuel) ∧
  ∃ f, c.functions[i]? = some f ∧ im.entries[i]? = some f.entry ∧ P (c.enter s f x)

theorem call {i : Nat} {name : String} {run : Nat → Source Unit}
    {effects : Nat → List (Request Unit)} {P : Machine → Prop}
    (program : Native.Object.Info.Program sample im c)
    (exported : sample.findExport name = some i)
    (sig : Execution.signature sample i = some ⟨[], []⟩)
    (caller : Caller sample im X s host () [] x)
    (entry : beginCall sample im host.env i init [] (run 0))
    (inf : Diverges sample im (run 0) run effects)
    (room : ∀ j, (run j).charges.sum ≤ s.budget.toNat → (run j).charges.sum ≤ s.stackBytes)
    (finish : ∀ y, Simulation sample im X s host y (run 0) → P y) :
    Called im c s x name i P := by
  have reserved : Reserved sample im s host.env i init [] := by
    intro a first
    cases first.unique entry
    exact inf.covered room
  obtain ⟨found, f, t, atF, off, ty, ps, rs, invoke⟩ := program.invoke exported
    stateless.resolved stable (stateless.responsive stable) caller reserved
  cases Option.some.inj (ty.symm.trans sig)
  obtain ⟨_, start, fuel, sim, _⟩ := invoke trivial (by
    rw [← ps.length_eq, ← rs.length_eq]
    exact Nat.zero_le _)
  cases start.unique entry
  exact ⟨found, fun n => inf.fuel (fuel n), _, atF, off, finish _ sim⟩

def Exhausts (im : Native.Image) (X : Setting) (s : Site) (n : Nat) (y : Machine) :=
  Runs X (callbackAt sample im X s host (32*n)) (Returned sample im X s host y (state n) 4 [])
    ((List.range n).map request) y

theorem recur (program : Native.Object.Info.Program sample im c)
    (cost : charge sample im 1 = 32) (caller : Caller sample im X s host () [] x)
    (room : 32*(s.budget.toNat/32) ≤ s.stackBytes) :
    Called im c s x "recur" 1 (Exhausts im X s (s.budget.toNat/32)) := by
  refine call program rfl rfl caller (recursive cost).1 (recursive cost).2 ?_ ?_
  · intro j within
    rw [charges, Mode.depth] at within ⊢
    omega
  · intro y sim
    exact sim.exhaustAt (Nat.mul_div_le _ _) _ _ (rejected cost _)

def Repeats (im : Native.Image) (X : Setting) (s : Site) (y : Machine) :=
  (s.budget.toNat < 32 → Exhausts im X s 0 y) ∧
  (32 ≤ s.budget.toNat → Continues X (callbackAt sample im X s host 32) y trace)

theorem repeat_calls (program : Native.Object.Info.Program sample im c)
    (cost : charge sample im 1 = 32) (header : charge sample im 2 = 32)
    (caller : Caller sample im X s host () [] x)
    (room : 32 ≤ s.budget.toNat → 32 ≤ s.stackBytes) :
    Called im c s x "repeat" 2 (Repeats im X s) := by
  refine call program rfl rfl caller (loop cost header).1 (loop cost header).2 ?_ ?_
  · intro j
    rw [loop_charge]
    exact room
  · intro y sim
    constructor
    · intro low
      exact sim.exhaustAt (Nat.zero_le _) [] (state 0) (.inl ⟨low, rfl, rfl⟩)
    · intro fits
      exact sim.divergeAt fits loopAt trace ⟨rfl, fun i =>
        ⟨(loop_charge i).le, (loop cost header).2.2 i⟩⟩

theorem exports :
    ∃ (im : Native.Image) (info : ByteArray) (c : Contents),
      Native.Object.compileObject wasm = .ok (Native.Object.elf im.code info) ∧
      ((Native.Object.elf im.code info).data.toList.drop 64).take im.code.size = im.code.data.toList ∧
      Native.Object.Info.read.run info.data.toList = .ok (c, []) ∧
      ∀ {X s x}, Caller sample im X s host () [] x →
        (32*(s.budget.toNat/32) ≤ s.stackBytes →
          Called im c s x "recur" 1 (Exhausts im X s (s.budget.toNat/32))) ∧
        ((32 ≤ s.budget.toNat → 32 ≤ s.stackBytes) →
          Called im c s x "repeat" 2 (Repeats im X s)) := by
  obtain ⟨im, info, c, file, _, _, text, parsed, program, cost, header⟩ := compiled
  exact ⟨im, info, c, file, text, parsed, fun caller =>
    ⟨recur program cost caller, repeat_calls program cost header caller⟩⟩

#print axioms exports

variable {a : SingleThread.Boundary}

theorem Repeats.steps (run : Repeats im X s a.guest) (enough : 32 ≤ s.budget.toNat) :
    SingleThread.Follows sample im X s host 32 a trace ∧
    ∀ n, ∃ b, SingleThread.Path sample im X s host 32 a ((List.range n).map request) b := by
  have full := SingleThread.follows (a := a) (SingleThread.responds stateless stable) (run.2 enough)
  exact ⟨full, fun n => (loop_events n) ▸ full.prefix (4*n+1)⟩

theorem Exhausts.steps {n : Nat} (run : Exhausts im X s n a.guest) :
    ∃ b, SingleThread.Path sample im X s host (32*n) a ((List.range n).map request) b ∧
      Returned sample im X s host a.guest (state n) 4 [] b.guest :=
  SingleThread.path (SingleThread.responds stateless stable) run

#print axioms Repeats.steps
#print axioms Exhausts.steps

end LeanExe.X86.Tick
