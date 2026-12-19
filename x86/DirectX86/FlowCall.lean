module

public import DirectX86.Execution
public import DirectX86.LocalFlow
public import DirectX86.CompiledFrame

/-! Turn any all-input Flow proof for a word function into the ordinary
ABI rule. The body may modify its parameter slots. -/

@[expose] public section

namespace LeanExe.X86.Slot
open Wasm

structure WordFlow (m : Module) (fn : Function) (n k peak steps : Nat)
    (code : List UInt8) : Prop where
  params : fn.params = List.replicate k .i64
  locals : fn.locals = []
  results : fn.results = [.i64]
  proof : ∀ ws : Words, ∃ us ps,
    Flow (callee m k n ws) ⟨[],[],ws⟩ ⟨[.i64],[.i64 (us k)],us⟩ ps [] fn.body code peak steps

theorem WordFlow.call {m : Module} {fn : Function} {i n k peak steps : Nat}
    {code : List UInt8} (h : WordFlow m fn n k peak steps code)
    (lookup : m.funcs[i]? = some fn) (ws : Words) :
    ∃ us, Interval n ws us code steps ∧ ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
      Wasm.run (fuel+1) m (m.imports.length+i) st (arguments k ws).reverse env =
        .Success [.i64 (us k)] st := by
  obtain ⟨us, ps, flow⟩ := h.proof ws
  refine ⟨us, flow.native, fun fuel st env => ?_⟩
  have run : Wasm.exec (fuel+1) m st (fn.toLocals (arguments k ws)) fn.body env =
      .Fallthrough st ⟨ps, [], [.i64 (us k)]⟩ := by
    simpa only [Function.toLocals, h.locals, List.map_nil, Point.source, callee, Context.update]
      using flow.exec fuel st env
  have len : fn.numParams = (arguments k ws).reverse.length := by
    simp [Function.numParams, h.params, arguments]
  have other : m.imports[m.imports.length+i]? = none := List.getElem?_eq_none (by omega)
  simp only [Wasm.run, other, Nat.add_sub_cancel_left, lookup, len,
    List.take_length, List.reverse_reverse, run, h.results, List.length_cons, List.length_nil,
    List.drop_length, List.append_nil, List.take_succ_cons, List.take_zero]

#print axioms WordFlow.call

end LeanExe.X86.Slot

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def checkFlow (o e : Disk) (entries : Array Nat) (idx k n : Nat) (body : List UInt8) : Bool :=
  match locate o e .code, entries[idx]? with
  | some code, some off =>
    let stop := entries[idx+1]?.getD (o.length 1)
    let bytes := argumentsBytes k ++ (body ++ Copy.normalBytes k)
    off + (exitAt k body + 21) == stop &&
      readWord o.text (off+34) / 8 == n && k < n &&
      (List.range k).all Copy.checkArg && Copy.checkResult k &&
      e.agrees (code+off+38) bytes.length ⟨⟨bytes⟩⟩
  | _, _ => false

theorem Artifacts.flow_call {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    {entries : Array Nat} {i k n peak steps : Nat} {fn : Wasm.Function} {body : List UInt8}
    (files : Artifacts src m o e) (image : compile m = .ok ⟨o.text, entries⟩)
    (lookup : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length+i) fn.numParams = none)
    (flow : WordFlow m fn n k peak steps body)
    (ok : checkFlow o e entries (m.imports.length+i) k n body = true) :
    ∃ code, locate o e .code = some code ∧ CorrectAt m o e entries code i fn := by
  obtain ⟨code, off, atCode, entry, room, fit, frame, reject⟩ := files.compiled_frame image lookup
  refine ⟨code, atCode, off, entry, room, fit, reject, ?_⟩
  simp only [checkFlow, atCode, entry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨stop, size⟩, space⟩, get⟩, put⟩, same⟩ := ok
  have eq : argumentsBytes k ++ (body ++ Copy.normalBytes k) =
      e.bytes (code+off+38) (argumentsBytes k ++ (body ++ Copy.normalBytes k)).length :=
    Disk.agrees_bytes same
  have mapped : e.codeSlice (code+off+38) (Copy.window k body).length = Copy.window k body := by
    unfold Disk.codeSlice Copy.window
    simp only [List.length_append, List.length_map] at eq ⊢
    rw [← eq, List.map_append, List.map_append]
  have arity : fn.numParams = k := by simp [Wasm.Function.numParams, flow.params]
  rw [← stop, show off + (exitAt k body + 21) - 21 = off + exitAt k body by omega,
    ← Nat.add_assoc] at frame
  rw [← stop, Nat.add_sub_cancel_left]
  refine ⟨fun _ => 4 + steps + 2*k + 14, ?_⟩
  intro words
  obtain ⟨us, _, source⟩ := flow.call lookup words
  have value : WordResult m (m.imports.length+i) fn.numParams words (us k) := by
    rw [arity]
    exact ⟨0, source⟩
  refine ⟨_, value, value.continues (fn := fn) (List.getElem?_eq_none (by omega))
    (by simpa using lookup) rfl, ?_⟩
  intro X a v start count sp base p q balance low caller scratch tmp
    init temps policy paid params existsSlot
  have sameBase : low = base := by
    apply BitVec.eq_of_toNat_eq
    simpa [extraWords, stack] using temps.adjacent
  subst low
  obtain ⟨result, interval, srcResult⟩ := flow.call lookup (Copy.placed scratch words k)
  rw [arguments_placed] at srcResult
  rw [arity] at value params
  rw [size] at init
  have val := value.unique (y := result k) ⟨0, srcResult⟩
  rw [val]
  exact Copy.invoke frame policy paid (init.layout mapped) ⟨get, put⟩
    params existsSlot space interval

#print axioms Artifacts.flow_call

end LeanExe.X86.Link
