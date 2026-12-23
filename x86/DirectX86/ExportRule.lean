module

public import DirectX86.VerifiedProof

/-! Combine a source specification parameterized by application inputs
with an arbitrary machine continuation. A caller never has to expose
the compiler's expression or its choice of lowering strategy. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def ExportRule {α : Type} (src : ByteArray) (m : Wasm.Module) (o e : Disk)
    (name : String) (fn : Wasm.Function) (pack : α → Words) (answer : α → UInt64) : Prop :=
  Object.compileObject src = .ok o.contents ∧ Artifacts src m o e ∧ m.imports = [] ∧
  ∃ i entries code off, m.findExport name = some i ∧ m.funcs[i]? = some fn ∧
    o.entries = some entries ∧ locate o e .code = some code ∧ entries[i]? = some off ∧
    let stop := entries[i+1]?.getD (o.length 1)
    let size := readWord o.text (off+34)
    let charge := readWord o.text (off+1)
    off + 59 ≤ stop ∧ stop ≤ o.length 1 ∧
    RejectsLinked e (code+off) (stop-off) size charge ∧
    ∃ steps : α → Nat, ∀ x,
      WordResult m i fn.numParams (pack x) (answer x) ∧
      Continues m i fn.numParams (pack x) (answer x) ∧
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
        {sp base p q balance low : U64} {caller scratch tmp : Words},
        MappedCall e (code+off) (stop-off) size (size/8) X a v start count sp base p q
          balance caller (pack x) scratch →
        Temporaries e (code+off) (stop-off) (extraWords m i fn) X v start count sp base p q low tmp →
        Budget.restartSafe X.config → charge ≤ balance.toNat → fn.numParams ≤ count → 0 < count →
        ∀ {Q : IntRegs → MachineView → Prop} {k : Nat},
          (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance low sp count
            (pack x) (answer x) b w → Reaches X Q k b w) →
          Reaches X Q (steps x + k) a v

theorem Artifacts.verified_export {α : Type} {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    {name : String} {fn : Wasm.Function} {i : Nat} {pack : α → Words} {answer : α → UInt64}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileVerified src = .ok o.contents)
    (exported : m.findExport name = some i) (lookup : m.funcs[i]? = some fn)
    (spec : ∀ x, WordResult m i fn.numParams (pack x) (answer x)) :
    ExportRule src m o e name fn pack answer := by
  obtain ⟨empty, entries, code, table, loc, calls⟩ := files.verified_calls fits compiled
  have call := calls i fn lookup rfl
  unfold CorrectAt at call
  rw [empty, List.length_nil, Nat.zero_add] at call
  obtain ⟨off, entry, room, extent, reject, steps, run⟩ := call
  refine ⟨(Object.compileVerified_iff.mp compiled).1, files, empty, i, entries, code, off,
    exported, lookup, table, loc, entry, room, extent, reject, fun x => steps (pack x), ?_⟩
  intro x
  obtain ⟨y, source, cont, native⟩ := run (pack x)
  have eq := source.unique (spec x)
  subst y
  refine ⟨spec x, cont, ?_⟩
  intro X a v start count sp base p q balance low caller scratch tmp
    mapped temps policy paid params slots Q k next
  rw [Nat.add_comm]
  exact (native mapped temps policy paid params slots).bind next

#print axioms Artifacts.verified_export

end LeanExe.X86.Link
