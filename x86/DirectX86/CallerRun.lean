module

public import DirectX86.CallContinuation

/-! Return to a live caller on both expression paths. The source
continuation may use arbitrary operands below the arguments. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Native
open LeanExe.X86.Runtime LeanExe.X86.Register

variable {X : Setting} {a : IntRegs} {v : MachineView} {bytes code : List Byte}
  {base off target slot pos len size n m steps charge k idx start slots : Nat} {exe : Disk}
  {sp frame p balance low delta : U64} {saves ws scratch tmp : Words}
  {mod : Wasm.Module} {t : Tree k} {fn : Wasm.Function}

theorem RunsLinked.caller (f : RunsLinked exe pos len size charge k n steps mod idx)
    (h : Window X a v bytes base off target slot delta)
    (ready : PreparedCall exe pos len size n X (prepare a slot) v (base+target) m sp frame p
      (addr (a.gpr.get .rsp) slot) balance saves (fromSlot ws slot) scratch)
    (covers : base+off+24 ≤ start+code.length)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat) (count : k ≤ m)
    (internal : mod.imports[idx]? = none)
    (atFn : mod.funcs[idx-mod.imports.length]? = some fn)
    (arity : fn.numParams = k)
    (context : CallerFrame X a v start slots slot m code ws p frame) :
    Reaches X (Continued X a v (pc (base+off) 24) p balance frame start slots slot m code ws mod idx k)
      (steps+5) a v := by
  have stack := covers.trans context.text
  have budget := covers.trans context.field
  have vector := covers.trans (context.old.vector context.space context.fits).before
  refine continueCall ?_ internal atFn arity context
  exact (f.through h ready stack budget vector policy enough count context.space).mono
    fun _ _ ⟨y, ret, run⟩ => ⟨y, ret, 0, run⟩

theorem RunsRegister.caller (f : RunsRegister exe pos size charge t mod idx)
    (h : Window X a v bytes base off target slot delta)
    (ready : PreparedCall exe pos (exitAt k (body t)+21) size (size/8) X (prepare a slot) v
      (base+target) m sp frame p (addr (a.gpr.get .rsp) slot) balance saves (fromSlot ws slot) scratch)
    (temp : Temporaries exe pos (exitAt k (body t)+21) (peak t) X v (base+target) m
      sp frame p (addr (a.gpr.get .rsp) slot) low tmp)
    (covers : base+off+24 ≤ start+code.length)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat) (count : k ≤ m)
    (internal : mod.imports[idx]? = none)
    (atFn : mod.funcs[idx-mod.imports.length]? = some fn)
    (arity : fn.numParams = k)
    (context : CallerFrame X a v start slots slot m code ws p low) :
    Reaches X (Continued X a v (pc (base+off) 24) p balance low start slots slot m code ws mod idx k)
      (registerSteps t (fromSlot ws slot)+5) a v := by
  have stack := covers.trans context.text
  have budget := covers.trans context.field
  have vector := covers.trans (context.old.vector context.space context.fits).before
  refine continueCall ?_ internal atFn arity context
  refine (f.through h ready temp stack budget vector policy enough count context.space).mono ?_
  rintro _ _ ⟨y, ret, _, run⟩
  rw [register_arguments] at run
  exact ⟨y, ret, run⟩

#print axioms RunsLinked.caller
#print axioms RunsRegister.caller

end LeanExe.X86.Link
