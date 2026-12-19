module

public import DirectX86.CallWindow

/-! Complete success rules from the first argument move through the
conditional branch after return, for either checked expression path. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Native
open LeanExe.X86.Runtime LeanExe.X86.Register

variable {X : Setting} {a : IntRegs} {v : MachineView} {bytes : List Byte}
  {base off target slot pos len size n m steps charge k idx : Nat} {exe : Disk}
  {sp frame p q balance low delta : U64} {caller words scratch tmp : Words}
  {mod : Wasm.Module} {t : Tree k}

theorem RunsLinked.through (f : RunsLinked exe pos len size charge k n steps mod idx)
    (h : Window X a v bytes base off target slot delta)
    (ready : PreparedCall exe pos len size n X (prepare a slot) v (base+target) m sp frame p q
      balance caller words scratch)
    (stack : base+off+24 ≤ frame.toNat) (budget : base+off+24 ≤ p.toNat)
    (vector : base+off+24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat)
    (count : k ≤ m) (space : 0 < m) :
    Reaches X (fun d u => ∃ y : UInt64,
      Returned X a v (pc (base+off) 24) p q balance frame m words y d u ∧
      ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
        Wasm.run (fuel+1) mod idx st (arguments k words).reverse host = .Success [.i64 y] st)
      (steps+5) a v := by
  refine h.run stack budget vector ?_
  exact fun _ regs op => f.invoke op (ready.regs regs) policy enough count space

theorem RunsRegister.through (f : RunsRegister exe pos size charge t mod idx)
    (h : Window X a v bytes base off target slot delta)
    (ready : PreparedCall exe pos (exitAt k (body t)+21) size (size/8) X (prepare a slot) v
      (base+target) m sp frame p q balance caller words scratch)
    (temp : Temporaries exe pos (exitAt k (body t)+21) (peak t) X v (base+target) m
      sp frame p q low tmp)
    (stack : base+off+24 ≤ low.toNat) (budget : base+off+24 ≤ p.toNat)
    (vector : base+off+24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat)
    (count : k ≤ m) (space : 0 < m) :
    Reaches X (fun d u => ∃ y : UInt64,
      Returned X a v (pc (base+off) 24) p q balance low m words y d u ∧
      y = (t.close (args k words)).eval.toUInt64 ∧
      ∃ extra : Nat, ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
        Wasm.run (fuel+extra+1) mod idx st (params (args k words)).reverse host =
          .Success [.i64 y] st)
      (registerSteps t words+5) a v := by
  refine h.run stack budget vector ?_
  intro b regs op
  obtain ⟨run, source⟩ := f.invoke op (ready.regs regs) temp policy enough count space
  exact run.mono fun _ _ done => ⟨_, done, rfl, source⟩

#print axioms RunsLinked.through
#print axioms RunsRegister.through

end LeanExe.X86.Link
