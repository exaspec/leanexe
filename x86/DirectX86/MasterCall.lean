module

public import DirectX86.MasterLookup
public import DirectX86.ClosedRun
public import Verified.Master

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm LeanExe.Pipeline LeanExe.Runtime Verified Execution

variable {α β : Type} [Represent α] [Represent β] {m : Wasm.Module} {im : Image} {c : Contents}
  {tables : List (Array UInt64)} {name : String} {B : α → Nat} {D : α → Prop} {R : α → β → Prop}

theorem Program.master (p : Program m im c) (closed : m.imports = [])
    (source : Verified.Master m tables name B D R) :
    ∃ idx fn f, ∃ eval : α → β, functionIndex c.exports name.toUTF8.data.toList = some idx ∧
      m.funcs[idx]? = some fn ∧ c.functions[idx]? = some f ∧ Identifies m im idx f ∧
      ∀ (heap : Heap) (store : Store Unit) (params : List Value) (x : α),
        Shape m store → typed params fn.params →
        Verified.Ready m tables heap store → Represent.borrowed heap store params x →
        Separate store (Represent.moves store params x) (Represent.reads store params x) →
        (∀ i (hi : i < tables.length), Apart store (Represent.moves store params x)
          ((tableAddr tables i).toNat, 8 * (tables[i].size + 1))) →
        D x → heap.Within store m (B x) →
        ∃ n final values, ∃ heap' : Heap, Direct m im idx f.entry store params n final values ∧
          R x (eval x) ∧ Represent.owned heap' final values.reverse (eval x) ∧
          Verified.Ready m tables heap' final ∧ heap'.top.toNat ≤ heap.top.toNat + B x ∧
          ∀ r, heap.Region r → 0 < r.2 → Apart store (Represent.moves store params x) r →
            (∀ a, r.1 ≤ a → a < r.1 + r.2 → final.mem.bytes a = store.mem.bytes a) ∧
              heap'.Region r ∧ Represent.outside final values.reverse (eval x) r := by
  obtain ⟨idx,member,eval,run⟩ := source
  obtain ⟨found,fn,f,hit,row,abi⟩ := p.lookup closed member
  refine ⟨idx,fn,f,eval,found,hit,row,abi,?_⟩
  intro heap store params x shape types ready args sep tables domain room
  obtain ⟨n,final,values,⟨heap',post⟩,machine⟩ := Implements.direct p.body p.scalarValid closed hit abi.1 types shape
    (run Host.empty.env heap store params x ready args sep tables domain room)
  exact ⟨n,final,values,heap',machine,post⟩

#print axioms Program.master

end LeanExe.X86.Native.Object.Info
