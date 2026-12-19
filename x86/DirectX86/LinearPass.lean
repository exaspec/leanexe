module

public import DirectX86.LinearFrame
public import DirectX86.VerifiedProof

/-! Recover code generation and all-input execution together. The
builder at function entry comes from the same run as the linked image. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Slot LeanExe.X86.Link

def LinearPass (m : Wasm.Module) (im : Image) (i : Nat) (fn : Wasm.Function)
    (final : Builder) (a : Linear.Effect) : Prop :=
  let idx := m.imports.length+i
  let n := im.slotsAt idx
  selected m idx fn.numParams = none ∧
  Linear.validate fn n = some a ∧
  WordFlow m fn n fn.params.length a.peak a.steps a.code ∧
  checkFlow im.code im.entries idx fn.params.length n a.code = true ∧
  ∃ b marked f entered checked c,
    (earlier m 4096 i).run (initialBuilder m) = .ok ((), b) ∧
    (mark idx).run b = .ok ((), marked) ∧
    (enter fn).run marked = .ok (f, entered) ∧
    let after := extend entered a.code a.peak
    (sequence m f 4096 [returnsTo f fn] [] fn.body).run entered = .ok (some [.i64], after) ∧
    (checkEnd fn.results.reverse (some [.i64])).run after = .ok ((), checked) ∧
    (leave f).run checked = .ok ((), c) ∧
    (later m 4096 i).run c = .ok ((), final)

theorem Origin.linear {m : Wasm.Module} {im : Image} {i : Nat} {fn : Wasm.Function} {b : Builder}
    (h : Origin m 4096 i fn b) (outside : hasCallProof m i fn = false)
    (ok : im.verifyCall m i fn = true) :
    ∃ a, LinearPass m im i fn b a := by
  have stack : selected m (m.imports.length+i) fn.numParams = none := by
    cases sel : selected m (m.imports.length+i) fn.numParams with
    | none => rfl
    | some t => simp [hasCallProof, sel] at outside
  obtain ⟨before, c, early, late, pass, _⟩ := h
  obtain ⟨marked, f, entered, after, endStack, checked, label, frame, body, valid, done⟩ :=
    stack_body pass stack
  simp only [Image.verifyCall, outside, Bool.false_or] at ok
  split at ok
  · contradiction
  · rename_i a accepted
    have generated := Linear.emitted m accepted (enter_types frame).1 4095 [returnsTo f fn] entered
    rw [generated] at body
    cases body
    exact ⟨a, stack, accepted, Linear.validate_ok m accepted, ok, before, marked, f, entered,
      checked, c, early, label, frame, generated, valid, done, late⟩

theorem Object.verified_passes {src obj : ByteArray} (result : compileVerified src = .ok obj) :
    ∃ m im info b, Wasm.Encoding.decode src = .ok m ∧ m.imports = [] ∧
      compile m = .ok im ∧ describe m im = .ok info ∧ obj = elf im.code info ∧
      (generate m 4096).run (initialBuilder m) = .ok ((), b) ∧
      entryOffsets b (m.imports.length + m.funcs.length) = .ok im.entries ∧
      checkedLink b im.entries = .ok im.code ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧
      ∀ i fn, m.funcs[i]? = some fn →
        Origin m 4096 i fn b ∧
        (hasCallProof m i fn = false → ∃ a, LinearPass m im i fn b a) ∧
        ∀ e : Disk, ∀ code, im.code.data.toList = e.bytes code im.code.size →
          ImageCall m im.code im.entries e code i fn := by
  obtain ⟨ordinary, all⟩ := compileVerified_iff.mp result
  obtain ⟨m, _, _, decoded, _⟩ := compileObject_decoded ordinary
  obtain ⟨im, info, b, image, desc, file, gen, entries, link, bytes, origins⟩ :=
    compiled_origins decoded ordinary
  have ok := all m im decoded image
  obtain ⟨empty, each⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨m, im, info, b, decoded, List.isEmpty_iff.mp empty, image, desc, file, gen, entries,
    link, bytes, ?_⟩
  intro i fn lookup
  have valid : im.verifyCall m i fn = true :=
    List.all_eq_true.mp each (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)
  have pass := origins i fn lookup
  exact ⟨pass, fun outside => pass.linear outside valid,
    fun _ _ same => Image.call image same lookup valid⟩

#print axioms Origin.linear
#print axioms Object.verified_passes

end LeanExe.X86.Native
