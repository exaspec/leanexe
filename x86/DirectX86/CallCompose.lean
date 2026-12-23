module

public import DirectX86.CallResume
public import DirectX86.CompiledRegister

/-! Composition at the caller's own instruction, on either budget path. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Native
open LeanExe.X86.Runtime LeanExe.X86.Register

variable {X : Setting} {a : IntRegs} {v : MachineView} {site start : Nat}
  {offset sp base p q balance low : U64} {code : List Byte} {caller words scratch tmp : Words}
  {exe : Disk} {pos len size n m charge k idx : Nat} {mod : Wasm.Module} {t : Tree k}

theorem RunsRegister.invoke (f : RunsRegister exe pos size charge t mod idx)
    (siteOp : DirectCall X a v site start offset code)
    (ready : PreparedCall exe pos (exitAt k (body t)+21) size (size/8) X a v start m sp base p q
      balance caller words scratch)
    (temp : Temporaries exe pos (exitAt k (body t)+21) (peak t) X v start m sp base p q low tmp)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat)
    (count : k ≤ m) (space : 0 < m) :
    let tuple := args k words
    let y := (t.close tuple).eval.toUInt64
    Reaches X (Resumed X a v site p q balance low m words y) (registerSteps t words + 1) a v ∧
    ∃ extra : Nat, ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
      Wasm.run (fuel + extra + 1) mod idx st (params tuple).reverse host = .Success [.i64 y] st := by
  obtain ⟨extra, correct⟩ := f
  obtain ⟨source, execute⟩ := correct words
  refine ⟨(ready.enter siteOp).bind ?_, extra, source⟩
  rintro b w ⟨entered, mapped⟩
  have run := execute mapped (temp.enter ready entered) policy enough count space
  have := temp.adjacent
  exact run.mono fun _ _ => ready.resume entered (by omega)

theorem RejectsLinked.invoke (f : RejectsLinked exe pos len size charge)
    (siteOp : DirectCall X a v site start offset code)
    (ready : PreparedCall exe pos len size n X a v start m sp base p q balance caller words scratch)
    (short : balance.toNat < charge) :
    Reaches X (fun c u =>
      c.rip = pc site 5 ∧ c.gpr = a.gpr.set .rax 4 ∧
      Outside X sp 3 v u ∧
      Cells X start (exe.codeSlice pos len) sp 3 (returnSlot caller site) u) 6 a v := by
  refine (ready.enter siteOp).bind (k := 5) ?_
  rintro b w ⟨⟨regs, out⟩, mapped⟩
  refine (f mapped short).mono ?_
  rintro c _ ⟨rfl, rip, result⟩
  refine ⟨rip, ?_, out, mapped.saves⟩
  rw [result, regs, Table.get_set_self, BitVec.add_assoc,
    show (16:U64) + 8 = 24 from rfl, ← ready.rsp]
  apply Table.ext
  intro g
  by_cases h : g = .rsp <;> simp [h, Table.get_set]

#print axioms RunsRegister.invoke
#print axioms RejectsLinked.invoke

end LeanExe.X86.Link
