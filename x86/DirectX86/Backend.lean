module

public import DirectX86.Coverage
public import DirectX86.CompiledRegister
public import DirectX86.CallAudit

/-! One contract for the ordinary object compiler and its import-free
restriction. The only link premise is preservation of the text bytes.
Neither a compiler image nor an expression witness is an input. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Link LeanExe.X86.Register LeanExe.X86.Runtime

/-- The expression chosen by the compiler determines the concrete
entry-to-return execution rule and the instruction count. -/
def ImplementsCall (m : Wasm.Module) (fn : Wasm.Function) (idx : Nat)
    (exe : Disk) (pos len size charge : Nat) : Prop :=
  (∃ t : Tree fn.numParams, selected m idx fn.numParams = some t ∧
    len = exitAt fn.numParams (body t) + 21 ∧ RunsRegister exe pos size charge t m idx) ∨
  (∃ t, selected m idx fn.numParams = none ∧ Slot.recognize fn = some t ∧
    let k := fn.params.length
    len = exitAt k (t.bytes k) + 21 ∧
    RunsLinked exe pos len size charge k (size/8) (4 + t.steps + 2*k + 14) m idx)

def FunctionContract (m : Wasm.Module) (im : Image) (exe : Disk) (code i : Nat)
    (fn : Wasm.Function) (requireCall : Bool) : Prop :=
  let idx := m.imports.length + i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off, im.entries[idx]? = some off ∧ off + 59 ≤ stop ∧ stop ≤ im.code.size ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    FrameContract fn (extraWords m idx fn) size charge (exe.bytes (code+off) 17)
      (exe.bytes (code+off+17) 21) (exe.bytes (code+(stop-21)) 21) ∧
    RejectsLinked exe (code+off) (stop-off) size charge ∧
    (requireCall = true → ImplementsCall m fn idx exe (code+off) (stop-off) size charge)

theorem function_contract {m : Wasm.Module} {im : Image} {exe : Disk} {code i : Nat}
    {fn : Wasm.Function} (image : compile m = .ok im)
    (same : im.code.data.toList = exe.bytes code im.code.size) (lookup : m.funcs[i]? = some fn) :
    FunctionContract m im exe code i fn (hasCallProof m i fn) := by
  obtain ⟨off, entry, room, fit, frame, reject⟩ := image_frame image same lookup
  refine ⟨off, entry, room, fit, frame, reject, ?_⟩
  intro accept
  cases selectedEq : selected m (m.imports.length+i) fn.numParams with
  | some t =>
    obtain ⟨j, atJ, span, _, _, _, _, _, _, run⟩ := image_register image same lookup selectedEq
    have eq := Option.some.inj (atJ.symm.trans entry)
    subst j
    exact .inl ⟨t, selectedEq, by omega, run⟩
  | none =>
    simp only [hasCallProof, selectedEq, Option.isSome_none, Bool.false_or] at accept
    obtain ⟨t, parsed⟩ := Option.isSome_iff_exists.mp accept
    obtain ⟨j, atJ, span, bound, proof⟩ :=
      compile_checked_expression image lookup selectedEq parsed
    have eq := Option.some.inj (atJ.symm.trans entry)
    subst j
    refine .inr ⟨t, selectedEq, parsed, by omega, ?_⟩
    rw [← span, Nat.add_sub_cancel_left]
    exact proof.runs same.symm bound

#print axioms function_contract

/-- A single image supplies both the import rules and all function
contracts. The caller need only preserve the emitted text slice. -/
def Object.Contracts (src obj : ByteArray) (requireAll : Bool) : Prop :=
  ∃ m im info, Wasm.Encoding.decode src = .ok m ∧ compile m = .ok im ∧
    Object.describe m im = .ok info ∧ obj = Object.elf im.code info ∧
    (requireAll = true → m.imports = []) ∧
    let text := (obj.data.toList.drop 64).take im.code.size
    text = im.code.data.toList ∧ Decoded (text.map UInt8.toBitVec) ∧
    (∀ i, i < m.imports.length → im.entries[i]? = some (22*i) ∧
      Dispatch.Handles i (((text.drop (22*i)).take 22).map UInt8.toBitVec)) ∧
    (∀ exe : Disk, ∀ code, exe.bytes code im.code.size = text →
      ∀ i fn, m.funcs[i]? = some fn →
        FunctionContract m im exe code i fn (requireAll || hasCallProof m i fn))

private theorem contracts {src obj : ByteArray} {requireAll : Bool}
    (compiled : Object.compileObject src = .ok obj)
    (all : ∀ m, Wasm.Encoding.decode src = .ok m → requireAll = true →
      m.imports = [] ∧ covered m = true) :
    Object.Contracts src obj requireAll := by
  obtain ⟨m, _, _, decoded, _⟩ := Object.compileObject_decoded compiled
  obtain ⟨im, info, image, desc, elfEq, bytes, walk⟩ := Object.compiled_payload decoded compiled
  refine ⟨m, im, info, decoded, image, desc, elfEq, fun yes => (all m decoded yes).1,
    bytes, walk, ?_, ?_⟩
  · rw [bytes]
    exact fun i bound => Image.import_dispatch (compile_imports image i bound)
  · intro exe code installed i fn lookup
    have run := function_contract image (bytes.symm.trans installed.symm) lookup
    cases requireAll with
    | false => exact run
    | true =>
      have accepted : hasCallProof m i fn = true :=
        List.all_eq_true.mp (all m decoded rfl).2 (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)
      rw [accepted] at run
      exact run

theorem Object.compiled_contracts {src obj : ByteArray} (h : Object.compileObject src = .ok obj) :
    Object.Contracts src obj false :=
  contracts h (fun _ _ no => nomatch no)

#print axioms Object.compiled_contracts

namespace Object

theorem compilePure_iff {src obj : ByteArray} :
    compilePure src = .ok obj ↔ compileObject src = .ok obj ∧
      ∀ m, Wasm.Encoding.decode src = .ok m → m.imports = [] ∧ covered m = true := by
  cases parsed : fromWasm src with
  | error msg =>
    unfold compilePure compileObject
    rw [parsed]
    exact iff_of_false (by intro h; contradiction) (by intro h; have := h.1; contradiction)
  | ok pair =>
    obtain ⟨m, im⟩ := pair
    have decoded : Wasm.Encoding.decode src = .ok m := by
      unfold fromWasm at parsed
      cases d : Wasm.Encoding.decode src with
      | error e => rw [d] at parsed; contradiction
      | ok x =>
        rw [d] at parsed
        change (do return (x, ← compile x)) = _ at parsed
        cases built : compile x with
        | error e => rw [built] at parsed; contradiction
        | ok image =>
          rw [built] at parsed
          exact congrArg Except.ok (Prod.mk.inj (Except.ok.inj parsed)).1
    have equation : compilePure src =
        if m.imports.isEmpty && covered m then compileObject src
        else .error "expected an import-free module with generic call proofs for all defined functions" := by
      unfold compilePure compileObject
      rw [parsed]
      rfl
    rw [equation]
    simp only [decoded, Except.ok.injEq, forall_eq', Bool.and_eq_true, List.isEmpty_iff]
    split <;> simp_all

theorem compilePure_correct {src obj : ByteArray} (h : compilePure src = .ok obj) :
    compileObject src = .ok obj ∧ Contracts src obj true := by
  obtain ⟨ordinary, all⟩ := compilePure_iff.mp h
  exact ⟨ordinary, contracts ordinary (fun m ok _ => all m ok)⟩

#print axioms compilePure_iff
#print axioms compilePure_correct

end Object
end LeanExe.X86.Native
