module

public import DirectX86.ControlObject

/-! Give the fixed-step and variable-step proofs a common continuation
rule. A source result at *any* sufficient fuel fixes the returned word. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def Execution (m : Module) (text : ByteArray) (entries : Array Nat) (e : Disk)
    (code i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let stop := entries[idx+1]?.getD text.size
  ∃ off, entries[idx]? = some off ∧ off + 59 ≤ stop ∧ stop ≤ text.size ∧
    let size := readWord text (off+34)
    let charge := readWord text (off+1)
    RejectsLinked e (code+off) (stop-off) size charge ∧
    ∀ {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {y : UInt64}
      {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
      {sp base p q balance low : U64} {caller args scratch tmp : Words},
      run (fuel+1) m idx st (arguments fn.numParams args).reverse host = .Success [.i64 y] st →
      MappedCall e (code+off) (stop-off) size (size/8) X a v start count sp base p q
        balance caller args scratch →
      Temporaries e (code+off) (stop-off) (extraWords m idx fn) X v start count sp base p q low tmp →
      Budget.restartSafe X.config → charge ≤ balance.toNat → fn.numParams ≤ count → 0 < count →
      Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

variable {m : Module} {text : ByteArray} {entries : Array Nat} {e : Disk}
  {code i : Nat} {fn : Function}

theorem ImageCall.execution (h : ImageCall m text entries e code i fn) :
    Execution m text entries e code i fn := by
  obtain ⟨off, entry, room, fit, reject, steps, calls⟩ := h
  refine ⟨off, entry, room, fit, reject, ?_⟩
  intro α st host fuel y X a v start count sp base p q balance low caller args scratch tmp
    source init temp policy paid params enough
  obtain ⟨z, ⟨extra, result⟩, _, execute⟩ := calls args
  have actual := result fuel st host
  rw [run_fuel_mono (show fuel+1 ≤ fuel+extra+1 by omega) (by rw [source]; intro h; cases h),
    source] at actual
  cases actual
  have machine := execute init temp policy paid params enough
  cases eq : steps args with
  | zero => rw [eq] at machine; exact .done machine
  | succ s => rw [eq] at machine; exact .more machine fun _ _ ok => .done ok

theorem PathCall.execution (h : PathCall m text entries e code i fn)
    (stack : selected m (m.imports.length+i) fn.numParams = none) :
    Execution m text entries e code i fn := by
  obtain ⟨off, entry, room, fit, reject, execute⟩ := h
  refine ⟨off, entry, room, fit, reject, ?_⟩
  intro α st host fuel y X a v start count sp base p q balance low caller args scratch tmp
    source init temp policy paid params enough
  have same : low = base := by
    apply BitVec.eq_of_toNat_eq
    simpa [extraWords, stack] using temp.adjacent
  subst low
  exact execute source init policy paid params enough

#print axioms ImageCall.execution
#print axioms PathCall.execution

end LeanExe.X86.Link
