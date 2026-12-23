module

public import DirectX86.PureCall
public import DirectX86.CompiledRegister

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

theorem selected_empty {tree : Runtime.Tree k} (sel : selected m i k = some tree) :
    m.imports = [] := by
  unfold selected at sel
  split at sel
  · rename_i pick
    cases h : m.imports with
    | nil => rfl
    | cons => simp [smallBody,h] at pick
  · contradiction

theorem wordParams (types : typed args (List.replicate k .i64))
    (read : AtWords ws 0 args) :
    args = LeanExe.X86.params (Register.args k ws) := by
  have size : args.length = k := by simpa using types.length
  apply List.ext_getElem
  · simp [LeanExe.X86.params,size]
  intro i lo hi
  have bound : i < k := by omega
  obtain ⟨v,hit,ok⟩ := types.read (i := i) (t := .i64) (by simp [bound])
  obtain ⟨val,rfl⟩ := Fuel.type_i64 ok
  have same := read _ _ hit
  rw [Nat.zero_add] at same
  have eq := UInt64.toBitVec_inj.mp (show (ws i).toBitVec = val.toBitVec from same)
  rw [(List.getElem?_eq_some_iff.mp hit).2]
  simp only [LeanExe.X86.params,List.getElem_ofFn,Register.args,eq]

theorem Callers.selectedResult (found : e.m.funcs[j]? = some fn)
    (types : typed args fn.params) (read : AtWords ws 0 args)
    (trail : Callers g s origin fn.results calls stack) (ok : e.good st)
    (sel : selected e.m (e.m.imports.length+j) fn.numParams = some tree)
    (funds : charge e.m g.image (e.m.imports.length+j) ≤ s.budget.toNat)
    (valueEq : value = (tree.close (Register.args fn.numParams ws)).eval.toUInt64)
    (done : Returned e.m g.image X s e.h origin st 0 [.i64 value] z)
    (vals : ExactVector X z.v s [.i64 value]) :
    Execution.Runs X g.host
      (Related (Matched g (invocation e g.image j fn st args calls stack))) [] z := by
  obtain ⟨_,extra,compute⟩ := Register.selected_run sel
  obtain ⟨params,results⟩ := Register.selected_signature found sel
  have paramsEq := wordParams (params ▸ types : typed args (List.replicate fn.numParams .i64)) read
  have eval := compute (Register.args fn.numParams ws) 0 st e.h.env
  rw [← paramsEq,← valueEq] at eval
  have output : typed [Value.i64 value].reverse fn.results := by rw [results]; exact ⟨trivial,trivial⟩
  refine (trail.resume (vs := [.i64 value]) (frame := allocate e.m g.image (e.m.imports.length+j))
    ok.2 output done vals g.host).mono ?_
  exact fun _ hit => inline_call found types trail ok sel (selected_empty sel) eval funds hit

#print axioms selected_empty
#print axioms wordParams
#print axioms Callers.selectedResult

end LeanExe.X86.Execution.Sim
