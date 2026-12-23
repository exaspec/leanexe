module

public import DirectX86.InstalledContracts
public import DirectX86.CallContinuation

/-! One execution and continuation rule for both lowering strategies.
The machine caller supplies a mapped frame, argument vector and space for
the selected temporaries. No expression or selection evidence is needed. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Register LeanExe.X86.Runtime
open LeanExe.X86.Dispatch LeanExe.X86.Slot

theorem WordResult.unique {m : Wasm.Module} {idx k : Nat} {words : Words} {x y : UInt64}
    (l : WordResult m idx k words x) (r : WordResult m idx k words y) : x = y := by
  obtain ⟨n, left⟩ := l
  obtain ⟨j, right⟩ := r
  have a := left j (m.initialStore : Wasm.Store Unit) {}
  have b := right n (m.initialStore : Wasm.Store Unit) {}
  rw [Nat.add_comm j n, b] at a
  cases a
  rfl

def Executes (m : Wasm.Module) (fn : Wasm.Function) (idx : Nat) (e : Disk)
    (pos len size charge : Nat) : Prop :=
  ∃ steps : Words → Nat, ∀ words : Words, ∃ y,
    WordResult m idx fn.numParams words y ∧ Continues m idx fn.numParams words y ∧
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
      {sp base p q balance low : U64} {caller scratch tmp : Words},
      MappedCall e pos len size (size/8) X a v start count sp base p q balance caller words scratch →
      Temporaries e pos len (extraWords m idx fn) X v start count sp base p q low tmp →
      Budget.restartSafe X.config → charge ≤ balance.toNat → fn.numParams ≤ count → 0 < count →
      Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count words y)
        (steps words) a v

theorem execute {m : Wasm.Module} {fn : Wasm.Function} {i : Nat}
    {e : Disk} {pos len size charge : Nat}
    {im : Native.Image} (compiled : Native.compile m = .ok im) (atFn : m.funcs[i]? = some fn)
    (call : ImplementsCall m fn (m.imports.length+i) e pos len size charge) :
    Executes m fn (m.imports.length+i) e pos len size charge := by
  have cont {words : Words} {y : UInt64}
      (result : WordResult m (m.imports.length+i) fn.numParams words y) :
      Continues m (m.imports.length+i) fn.numParams words y :=
    result.continues (fn := fn) (List.getElem?_eq_none (by omega))
      (by simpa using atFn) rfl
  rcases call with ⟨t, sel, rfl, extra, run⟩ | ⟨t, sel, parsed, stack⟩
  · refine ⟨registerSteps t, ?_⟩
    intro words
    obtain ⟨source, machine⟩ := run words
    have result : WordResult m (m.imports.length+i) fn.numParams words
        (t.close (Register.args fn.numParams words)).eval.toUInt64 := by
      refine ⟨extra, ?_⟩
      intro α fuel st host
      rw [← register_arguments]
      exact source fuel st host
    refine ⟨_, result, cont result, ?_⟩
    simp only [extraWords, sel]
    exact machine
  · obtain ⟨_, run⟩ := stack
    refine ⟨fun _ => 4 + t.steps + 2*fn.params.length + 14, ?_⟩
    intro words
    obtain ⟨_, _, _, _, checked⟩ := compile_checked_expression compiled atFn sel parsed
    obtain ⟨values, _, _, _, source⟩ := checked.function words
    have result : WordResult m (m.imports.length+i) fn.numParams words
        (values fn.params.length) := ⟨0, source⟩
    refine ⟨_, result, cont result, ?_⟩
    intro X a v start count sp base p q balance low caller scratch tmp
      mapped space policy paid fits room
    have eq : low = base := by
      apply BitVec.eq_of_toNat_eq
      simpa [extraWords, sel] using space.adjacent
    subst low
    obtain ⟨y, machine, source⟩ := run mapped policy paid fits room
    have eq := result.unique (y := y) ⟨0, source⟩
    rw [eq]
    exact machine

/-- One ABI rule per function. The function extent and both frame
immediates are read from the actual object. The position is in the
linked executable. -/
def CorrectAt (m : Wasm.Module) (o e : Disk) (entries : Array Nat) (code i : Nat)
    (fn : Wasm.Function) : Prop :=
  let idx := m.imports.length + i
  let stop := entries[idx+1]?.getD (o.length 1)
  ∃ off, entries[idx]? = some off ∧ off + 59 ≤ stop ∧ stop ≤ o.length 1 ∧
    let size := readWord o.text (off+34)
    let charge := readWord o.text (off+1)
    RejectsLinked e (code+off) (stop-off) size charge ∧
    Executes m fn idx e (code+off) (stop-off) size charge

def Calls (m : Wasm.Module) (o e : Disk) (all : Bool) : Prop :=
  ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
    (∀ i fn, m.funcs[i]? = some fn → (all || hasCallProof m i fn) = true →
      CorrectAt m o e entries code i fn)

theorem LinkedContracts.calls {m : Wasm.Module} {o e : Disk} {all : Bool}
    (h : LinkedContracts m o e all) : Calls m o e all := by
  obtain ⟨entries, code, loc, image, table, _, _, _, _, _, _, run⟩ := h
  refine ⟨entries, code, table, loc, ?_⟩
  intro i fn atFn covered
  obtain ⟨off, entry, lo, hi, _, reject, result⟩ := run i fn atFn
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  unfold CorrectAt
  rw [← len]
  exact ⟨off, entry, lo, hi, reject, execute image atFn (result covered)⟩

/-- The ordinary driver supplies this rule on both recognized paths.
Coverage is a computable predicate on the source function. -/
theorem Artifacts.calls {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileObject src = .ok o.contents) :
    Calls m o e false :=
  (files.ordinary fits compiled).calls

/-- The restricted driver supplies both budget paths and a caller
continuation for every defined function, including hidden helpers. -/
theorem Artifacts.all_calls {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compilePure src = .ok o.contents) :
    m.imports = [] ∧
    ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
      ∀ i fn, m.funcs[i]? = some fn → CorrectAt m o e entries code i fn := by
  obtain ⟨entries, code, table, loc, run⟩ := (files.pure fits compiled).calls
  exact ⟨((Object.compilePure_iff.mp compiled).2 m files.decoded).1, entries, code,
    table, loc, fun i fn found => run i fn found rfl⟩

#print axioms WordResult.unique
#print axioms execute
#print axioms LinkedContracts.calls
#print axioms Artifacts.calls
#print axioms Artifacts.all_calls

end LeanExe.X86.Link
