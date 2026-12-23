module

public import DirectX86.SelectedValue
public import DirectX86.RegisterTravel
public import DirectX86.StackStart
public import DirectX86.ShortResult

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
variable {tree : Runtime.Tree fn.numParams} {fuel : Nat} {value : UInt64}

theorem registerStart (found : e.m.funcs[j]? = some fn)
    (sel : selected e.m (e.m.imports.length+j) fn.numParams = some tree) :
    Accepts g j fn := by
  intro st args calls stack s origin types trail entry funds space
  obtain ⟨head,tail,defn⟩ := definition g.gen found
  obtain ⟨f,slots,first,last,code⟩ := defn.register g.gen.built found sel
  have small := (Register.selected_run sel).1
  have res : f.results = fn.results := code.results
  have result : f.results = [.i64] := res.trans (Register.selected_signature found sel).2
  have locals : f.locals = fn.params := code.locals.trans (List.append_nil _)
  have direct : directFrame {fn with locals := []} = true := by
    have : fn.params.length ≤ 8 := Nat.le_trans small (by decide)
    simp [directFrame,this]
  obtain ⟨F,run⟩ := entry.setup (g := g) found types funds space defn code.toEdges rfl
    (by simp [Encoding.Spec.Validity.Types]) (Copies.direct direct)
  have account := (frame_at g.gen.built found defn.entry).2.2.accounts
  simp only [extraWords,sel] at account
  obtain ⟨room,slice,ending⟩ := code.body.planned small locals
  have fit := room_of_edges code.toEdges
  refine Execution.Runs.bind (xs := []) (ys := []) run ?_
  rintro y ⟨ws,here,inputs⟩
  have read : AtWords ws 0 args := by
    simpa only [Wasm.Function.toLocals,List.map_nil,List.append_nil] using inputs.read
  have ready : e.good st := ⟨here.1.data.toShape,here.1.admits⟩
  have eval := here.register slice small (Nat.lt_of_lt_of_le room fit) account
  rw [← ending] at eval
  refine Execution.Runs.bind (xs := []) (ys := []) (of_reaches eval y.f) ?_
  rintro ⟨a,v,u⟩ ⟨done,eq⟩
  change u = y.f at eq
  subst u
  let value := (tree.close (Register.args fn.numParams ws)).eval.toUInt64
  have output : Fits (put ws fn.numParams value) f.locals.length f.results.reverse [.i64 value] := by
    rw [locals,result]
    refine .cons ?_ .nil
    simp only [List.length_nil,Nat.add_zero,put,Wasm.Function.numParams,↓reduceIte]
    exact .i64 _
  have cap : f.results.length ≤ s.count := res.symm ▸ (entry.capacity found).2
  obtain ⟨_,closed⟩ := done.shortExit code.toEdges.departures rfl
    (show f.results.length ≤ 1 by rw [result]; exact Nat.le_refl _) fit output cap
  refine Execution.Runs.bind (xs := []) (ys := []) (of_reaches closed y.f) ?_
  rintro ⟨b,w,u⟩ ⟨⟨ret,exactVec⟩,eq⟩
  change u = y.f at eq
  subst u
  exact trail.selectedResult found types read ready sel funds rfl ret exactVec

theorem start_all (copy : ∀ {j : Nat} {fn}, e.m.funcs[j]? = some fn → directFrame fn = false →
    Copies e X fn) : Entries g := by
  apply entries
  intro j fn found
  cases sel : selected e.m (e.m.imports.length+j) fn.numParams with
  | some tree => exact registerStart found sel
  | none =>
    apply stackStart found sel
    cases direct : directFrame fn with
    | true => exact Copies.direct direct
    | false => exact copy found direct

#print axioms registerStart
#print axioms start_all

end LeanExe.X86.Execution.Sim
