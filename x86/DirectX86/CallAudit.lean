module

public import DirectX86.ImportCall

/-! Use the decoder's final boundary map to find direct calls. The
compiler's patch list is not a hypothesis of the call theorem. -/

@[expose] public section

open X86
namespace LeanExe.X86.Native

def AfterCall (text : List UInt8) (entries : Array Nat) (pos : Nat) : Prop :=
  let stop := enclosingEnd entries text.length pos
  let status := pos+5
  status+8+21 ≤ stop ∧ stop ≤ text.length ∧
    Starts (text.map UInt8.toBitVec) status ∧ Starts (text.map UInt8.toBitVec) (status+2) ∧
    Starts (text.map UInt8.toBitVec) (status+8) ∧ Starts (text.map UInt8.toBitVec) (stop-21) ∧
    Link.statusOK (((text.drop status).take 8).map UInt8.toBitVec)
      (Bits.ofNat 64 (stop-21-(status+8))) = true

theorem afterCall {code : ByteArray} {marks : Array Bool} {entries : Array Nat} {p : Nat}
    (scan : boundaries code = .ok marks) (ok : afterCallOK code marks entries p = true) :
    AfterCall code.data.toList entries p := by
  simp only [afterCallOK, Bool.and_eq_true, decide_eq_true_eq, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left] at ok
  obtain ⟨⟨⟨⟨⟨⟨room, fits⟩, test⟩, jne⟩, next⟩, exit⟩, checked⟩ := ok
  simp only [AfterCall, Array.length_toList]
  exact ⟨room, fits, boundaries_starts scan test, boundaries_starts scan jne,
    boundaries_starts scan next, boundaries_starts scan exit, checked⟩

/-- A direct call in the decoder walk has an instance move and a
stack-relative argument load immediately before it. Its destination is
one of the entries and its relative displacement is checked after linking. -/
def Audited (text : List UInt8) (entries : Array Nat) (pos : Nat) : Prop :=
  ∃ start target slot i : Nat, pos = start + 11 ∧ start + 16 ≤ text.length ∧
    Starts (text.map UInt8.toBitVec) start ∧ Starts (text.map UInt8.toBitVec) (start+3) ∧
    Starts (text.map UInt8.toBitVec) pos ∧ entries[i]? = some target ∧
    Starts (text.map UInt8.toBitVec) target ∧
    Link.checkSite (((text.drop start).take 16).map UInt8.toBitVec) start target slot = true ∧
    AfterCall text entries pos

theorem directOK_audited {code : ByteArray} {marks : Array Bool} {entries : Array Nat} {p : Nat}
    (scan : boundaries code = .ok marks)
    (targets : entries.all (marked marks) = true)
    (all : directCallsOK code marks entries = true)
    (hit : marked marks p = true) (opcode : code.data[p]? = some 0xe8) :
    Audited code.data.toList entries p := by
  have lt : p < code.size := (Array.getElem?_eq_some_iff.mp opcode).choose
  have ok := Array.all_eq_true_iff_forall_mem.mp all p (Array.mem_range.mpr lt)
  simp only [directOK, hit, opcode, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, Array.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨room, fits⟩, move⟩, lea⟩, _⟩, member⟩, checked⟩, status⟩ := ok
  obtain ⟨i, entry⟩ := Array.mem_iff_getElem?.mp member
  refine ⟨p-11, (relativeTarget code (p+1)).toNat, readWord code (p-11+7) / 8, i, by omega, ?_,
    boundaries_starts scan move, boundaries_starts scan lea,
    boundaries_starts scan hit, entry, boundaries_starts scan
      (Array.all_eq_true_iff_forall_mem.mp targets _ member), ?_, afterCall scan status⟩
  · rw [Array.length_toList]
    change p - 11 + 16 ≤ code.size
    omega
  · simpa only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left] using checked

theorem compile_audited {m : Wasm.Module} {depth : Nat} {image : Image}
    (compiled : compile m depth = .ok image) :
    ∃ marks, boundaries image.code = .ok marks ∧
      ∀ p, marked marks p = true → image.code.data[p]? = some 0xe8 →
        Audited image.code.data.toList image.entries p := by
  obtain ⟨_, _, _, link⟩ := compile_link compiled
  obtain ⟨marks, scan, _, targets, all⟩ := checkedLink_checks link
  exact ⟨marks, scan, fun _ => directOK_audited scan targets all⟩

#print axioms compile_audited

/-- The call sites and candidate stubs are both read from the emitted
ELF text. For an import destination, derive the eight-step rule for
the matching source index from successful compilation alone. -/
theorem Object.compiled_direct {src obj : ByteArray} {m : Wasm.Module}
    (hd : Wasm.Encoding.decode src = .ok m) (hc : compileObject src = .ok obj) :
    ∃ image marks, compile m = .ok image ∧ boundaries image.code = .ok marks ∧
      let text := (obj.data.toList.drop 64).take image.code.size
      ∀ p, marked marks p = true → text[p]? = some 0xe8 →
        Audited text image.entries p ∧
        ∃ start target slot : Nat, p = start+11 ∧ target ∈ image.entries ∧
          let bytes := ((text.drop start).take 16).map UInt8.toBitVec
          Link.checkSite bytes start target slot = true ∧
          ∀ i, i < m.imports.length → image.entries[i]? = some target →
            Link.SiteTransfers m i start slot bytes
              (((text.drop (22*i)).take 22).map UInt8.toBitVec) := by
  obtain ⟨image, _, compiled, _, _, payload, _⟩ := compiled_payload hd hc
  obtain ⟨marks, scan, audit⟩ := compile_audited compiled
  refine ⟨image, marks, compiled, scan, ?_⟩
  simp only [payload, Array.getElem?_toList]
  intro p hit opcode
  have site := audit p hit opcode
  refine ⟨site, ?_⟩
  obtain ⟨start, target, slot, j, pos, _, _, _, _, entry, _, ok, _⟩ := site
  refine ⟨start, target, slot, pos, Array.mem_iff_getElem?.mpr ⟨j, entry⟩, ok, ?_⟩
  intro i lt dest
  have check := compile_imports compiled i lt
  obtain ⟨offset, stub⟩ := Image.import_dispatch check
  have eq := Option.some.inj (dest.symm.trans offset)
  subst target
  simp only [Image.importOK, dispatchOK, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at check
  refine @Link.siteTransfers m i start slot _ _ ok ?_ ?_
  · exact check.2.1.1.2
  · exact stub.transfers check.2.1.1.1

#print axioms Object.compiled_direct

end LeanExe.X86.Native
