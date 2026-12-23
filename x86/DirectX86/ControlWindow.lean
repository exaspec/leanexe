module

public import DirectX86.ControlExecution

/-! Compose native CALL, a checked callee with an input-dependent path,
RET and the caller's status test. The saved source operand suffix may
be arbitrary. The caller supplies a result specification for the source
and the normal machine placement and budget conditions. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Loop

theorem Execution.window {m : Wasm.Module} {fn : Wasm.Function} {i : Nat}
    {text : ByteArray} {e : Disk} {entries : Array Nat} {pos target : Nat}
    (correct : Execution m text entries e pos i fn) (atFn : m.funcs[i]? = some fn)
    (dest : entries[m.imports.length+i]? = some target) :
    let idx := m.imports.length+i
    let len := (entries[idx+1]?.getD text.size) - target
    let size := readWord text (target+34)
    let charge := readWord text (target+1)
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {bytes code : List Byte}
      {base off slot count start slots : Nat} {sp frame p balance low delta : U64}
      {saves ws scratch tmp : Words},
      let q := addr (a.gpr.get .rsp) slot
      let args := fromSlot ws slot
      Window X a v bytes base off target slot delta →
      PreparedCall e (pos+target) len size (size/8) X (prepare a slot) v (base+target)
        count sp frame p q balance saves args scratch →
      Temporaries e (pos+target) len (extraWords m idx fn) X v (base+target)
        count sp frame p q low tmp →
      base+off+24 ≤ start+code.length →
      CallerFrame X a v start slots slot count code ws p low →
      (balance.toNat < charge →
        Reaches X (fun d u =>
          d.rip = pc (base+off+16) 8 + delta ∧ d.gpr = (prepare a slot).gpr.set .rax 4 ∧
          Outside X sp 3 v u ∧ Cells X (base+target) (e.codeSlice (pos+target) len) sp 3
            (returnSlot saves (base+off+11)) u) 10 a v) ∧
      (Budget.restartSafe X.config → charge ≤ balance.toNat → fn.numParams ≤ count →
        ∀ y, WordResult m idx fn.numParams args y →
          Path X (fun b w =>
            Returned X a v (pc (base+off) 24) p q balance low count args y b w ∧
            Cells X start code (b.gpr.get .rsp) slots (put ws slot y) w ∧
            Continues m idx fn.numParams args y) a v) := by
  obtain ⟨entry, atEntry, _, _, reject, success⟩ := correct
  rw [dest] at atEntry
  cases atEntry
  intro idx len size charge X a v bytes code base off slot count start slots sp frame p balance
    low delta saves ws scratch tmp q args site ready temp covers context
  have stack := covers.trans context.text
  have budget := covers.trans context.field
  have vector := covers.trans (context.old.vector context.space context.fits).before
  have below := temp.adjacent
  have fits := ready.stack
  refine ⟨fun short => reject.through site ready short (by omega), ?_⟩
  intro policy paid room y result
  have cont := result.continues (fn := fn) (List.getElem?_eq_none (by unfold idx; omega))
    (by simpa [idx] using atFn) rfl
  obtain ⟨extra, run⟩ := result
  have source := run 0 (m.initialStore : Wasm.Store Unit) {}
  have bound := site.fits
  refine .more (setup site.prefixOK site.atStart (by omega) (site.code.take 16)) ?_
  rintro b _ ⟨rfl, regs, op⟩
  have prepared := ready.regs regs
  refine .more (prepared.enter op) ?_
  rintro c u ⟨entered, mapped⟩
  refine (success source mapped (temp.enter prepared entered) policy paid room context.space).bind ?_
  intro d t done
  have resumed := prepared.resume (site := base+off+11) entered (by omega) done
  refine .more (site.success regs resumed stack budget vector) ?_
  intro l z ret
  have index : slot < slots := by have := context.space; have := context.fits; omega
  exact .done ⟨ret, ret.frame context.old index context.space context.text
    context.field context.disjoint, cont⟩

#print axioms Execution.window

end LeanExe.X86.Link
