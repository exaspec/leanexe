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

def checkFlow (text : ByteArray) (entries : Array Nat) (idx k n : Nat) (body : List UInt8) (resultSlot : Nat := k) : Bool :=
  match entries[idx]? with
  | some off =>
    let stop := entries[idx+1]?.getD text.size
    let bytes := argumentsBytes k ++ (body ++ Copy.normalBytes resultSlot)
    off + (exitAt k body + 21) == stop &&
      readWord text (off+34) / 8 == n && resultSlot < n &&
      (List.range k).all Copy.checkArg && Copy.checkResult resultSlot &&
      ((text.extract (off+38) (off+38+bytes.length)).data.toList == bytes)
  | none => false

def ImageCall (m : Wasm.Module) (text : ByteArray) (entries : Array Nat) (e : Disk)
    (code i : Nat) (fn : Wasm.Function) : Prop :=
  let idx := m.imports.length + i
  let stop := entries[idx+1]?.getD text.size
  ∃ off, entries[idx]? = some off ∧ off + 59 ≤ stop ∧ stop ≤ text.size ∧
    let size := readWord text (off+34)
    let charge := readWord text (off+1)
    RejectsLinked e (code+off) (stop-off) size charge ∧
    Executes m fn idx e (code+off) (stop-off) size charge

theorem image_flow {m : Wasm.Module} {text : ByteArray} {e : Disk} {code : Nat}
    {entries : Array Nat} {i k n peak steps : Nat} {fn : Wasm.Function} {body : List UInt8}
    (image : compile m = .ok ⟨text, entries⟩) (installed : text.data.toList = e.bytes code text.size)
    (lookup : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length+i) fn.numParams = none)
    (flow : WordFlow m fn n k peak steps body)
    (ok : checkFlow text entries (m.imports.length+i) k n body = true) :
    ImageCall m text entries e code i fn := by
  obtain ⟨off, entry, room, fit, frame, reject⟩ := image_frame image installed lookup
  refine ⟨off, entry, room, fit, reject, ?_⟩
  simp only [checkFlow, entry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left] at ok
  obtain ⟨⟨⟨⟨⟨stop, size⟩, space⟩, get⟩, put⟩, same⟩ := ok
  have within : off+38 + (argumentsBytes k ++ (body ++ Copy.normalBytes k)).length ≤ text.size := by
    have extent : exitAt k body = 38 + (15*k + body.length + 39) := rfl
    have normal : (Copy.normalBytes k).length = 19 := rfl
    simp only [List.length_append, Copy.argLength, normal]
    omega
  rw [installed, e.sliceBytes _ _ (off+38) _ within, ← Nat.add_assoc code off 38] at same
  have eq := same.symm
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

#print axioms image_flow

theorem ImageCall.correct {m : Wasm.Module} {o e : Disk} {entries : Array Nat}
    {code i : Nat} {fn : Wasm.Function} (h : ImageCall m o.text entries e code i fn) :
    CorrectAt m o e entries code i fn := by
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  unfold CorrectAt
  rw [← len]
  exact h

theorem Artifacts.flow_call {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    {entries : Array Nat} {i k n peak steps : Nat} {fn : Wasm.Function} {body : List UInt8}
    (files : Artifacts src m o e) (image : compile m = .ok ⟨o.text, entries⟩)
    (lookup : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length+i) fn.numParams = none)
    (flow : WordFlow m fn n k peak steps body)
    (ok : checkFlow o.text entries (m.imports.length+i) k n body = true) :
    ∃ code, locate o e .code = some code ∧ CorrectAt m o e entries code i fn := by
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← len] at same
  exact ⟨code, loc, (image_flow image same lookup stack flow ok).correct⟩

#print axioms ImageCall.correct
#print axioms Artifacts.flow_call

end LeanExe.X86.Link
