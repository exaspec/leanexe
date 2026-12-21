module

public import DirectX86.Matched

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

variable {frame : Activation}

def backTo (e : Fuel.Env α) (st : Store α) (vs : List Value) (calls : List CallFrame)
    (frame : Activation) (stack : List Activation) : Source α :=
  ⟨e.backTo calls st vs, if calls.isEmpty then frame :: stack else stack⟩

theorem Callers.same (trail : Callers g s origin rs calls stack) :
    ∀ c ∈ calls, c.returningInstance = ⟨0⟩ := by
  induction trail with
  | root => simp
  | push _ _ _ ih =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · rfl
    exact ih _ rest

theorem Callers.resume (trail : Callers g s origin rs calls stack)
    (ok : e.h.admits st.host) (types : typed vs.reverse rs)
    (done : Returned e.m g.image X s e.h origin st 0 vs.reverse z)
    (vals : ExactVector X z.v s vs.reverse) :
    Quiet X z (Related (Matched g (backTo e st vs calls frame stack))) := by
  intro β host
  cases trail with
  | root =>
    exact .done ⟨0,.finished (out := .done vs) rfl done⟩
  | @push c calls stack i ty child origin l prog cs code prev back =>
    rw [← code.image] at done
    refine (back.success ok types done (fun _ => vals) host).mono ?_
    intro w act
    rw [List.reverse_reverse] at act
    exact ⟨_,.running code prev act⟩

theorem backTo.within (fit : frame.bytes + cost stack ≤ n) :
    (backTo e st vs calls frame stack).charges.sum ≤ n := by
  cases calls with
  | nil =>
    change cost (frame :: stack) ≤ n
    simpa only [cost,List.map_cons,List.sum_cons] using fit
  | cons => exact Nat.le_trans (Nat.le_add_left (cost stack) frame.bytes) fit

def leaving (prog : Program) (cs : List ControlFrame) :=
  (prog = [] ∧ cs = []) ∨ ∃ rest, prog = .ret::rest

theorem returnStep (last : leaving prog cs)
    (same : ∀ c ∈ calls, c.returningInstance = ⟨0⟩) :
    Move e.m im (active c st l prog cs calls stack) []
      (backTo e st (l.values.take c.view.frame.results.length) calls ⟨c.debit,false⟩ stack) := by
  cases calls with
  | nil =>
    unfold active ActiveConfig backTo Fuel.Env.backTo
    rw [← List.append_nil (l.values.take _)]
    rcases last with ⟨rfl,rfl⟩ | ⟨tail,rfl⟩
    · exact Move.step .finish
    · exact Move.step .returnFromFunction
  | cons head tail =>
    have eq := same head List.mem_cons_self
    rcases last with ⟨rfl,rfl⟩ | ⟨more,rfl⟩
    · exact Move.step (.returnFromCallFallthrough eq)
    · exact Move.step (.returnFromCallExplicit eq)

#print axioms Callers.resume
#print axioms returnStep

end LeanExe.X86.Execution.Sim
