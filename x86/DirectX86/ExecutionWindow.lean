module

public import DirectX86.Execution

/-! Eliminate the compiler strategy at a live call site. The lookup in
the installed entry table connects the call destination to the source
function. Both status paths start at the first argument move. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem CorrectAt.window {m : Wasm.Module} {fn : Wasm.Function} {i : Nat}
    {o e : Disk} {entries : Array Nat} {pos target : Nat}
    (correct : CorrectAt m o e entries pos i fn) (atFn : m.funcs[i]? = some fn)
    (dest : entries[m.imports.length+i]? = some target) :
    let idx := m.imports.length+i
    let len := (entries[idx+1]?.getD (o.length 1)) - target
    let size := readWord o.text (target+34)
    let charge := readWord o.text (target+1)
    ∃ steps : Words → Nat,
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
          Reaches X (Continued X a v (pc (base+off) 24) p balance low start slots slot
            count code ws m idx fn.numParams) (steps args+5) a v) := by
  obtain ⟨entry, atEntry, _, _, reject, steps, success⟩ := correct
  rw [dest] at atEntry
  cases atEntry
  refine ⟨steps, ?_⟩
  intro X a v bytes code base off slot count start slots sp frame p balance low delta
    saves ws scratch tmp q args site ready temp covers context
  have stack := covers.trans context.text
  have budget := covers.trans context.field
  have vector := covers.trans (context.old.vector context.space context.fits).before
  have below := temp.adjacent
  have fits := ready.stack
  refine ⟨fun short => reject.through site ready short (by omega), ?_⟩
  intro policy paid room
  refine continueCall (fn := fn) ?_ (List.getElem?_eq_none (by omega))
    (by simpa using atFn) rfl context
  refine site.run stack budget vector ?_
  intro b regs op
  have prepared := ready.regs regs
  obtain ⟨y, result, _, run⟩ := success args
  refine (prepared.enter op).bind ?_
  rintro c u ⟨entered, mapped⟩
  have done := run mapped (temp.enter prepared entered) policy paid room context.space
  exact done.mono fun _ _ post => ⟨y, prepared.resume entered (by omega) post, result⟩

#print axioms CorrectAt.window

end LeanExe.X86.Link
