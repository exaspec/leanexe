module

public import DirectX86.ObjectProof

/-! Split an exact compiler equality into kernel reductions on compact
intermediate data. No verifier is rerun on a different code buffer. -/

@[expose] public section

namespace LeanExe.X86.Native

def generated (m : Wasm.Module) :
    Option (List UInt8 × List Nat × List (Option Nat) × List (Nat × Label)) := do
  let count := m.imports.length + m.funcs.length
  let (_, b) ← ((generate m 4096).run { labels := Array.replicate count none }).toOption
  let entries ← (entryOffsets b count).toOption
  let bytes ← (link b).toOption
  return (bytes.data.toList, entries.toList, b.labels.toList, b.links.toList)

def patchesOK (code : ByteArray) (entries : Array Nat) (marks : Array Bool)
    (labels : Array (Option Nat)) (links : Array (Nat × Label)) : Bool :=
  links.all (targetOK { labels } code marks) && entries.all (marked marks)

private theorem succeeded {α} {e : Except String α} {x : α} (h : e.toOption = some x) :
    e = .ok x := by
  cases e <;> simp_all [Except.toOption]

private theorem ok_bind {α β} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

theorem compile_stages {m : Wasm.Module} {code : ByteArray} {entries : Array Nat}
    {marks : Array Bool} {labels : Array (Option Nat)} {links : Array (Nat × Label)}
    (gen : generated m =
      some (code.data.toList, entries.toList, labels.toList, links.toList))
    (scan : (boundaries code).toOption.map Array.toList = some marks.toList)
    (patch : patchesOK code entries marks labels links = true)
    (calls : directCallsOK code marks entries = true)
    (image : (checkImage m ⟨code, entries⟩).isOk = true) :
    compile m = .ok ⟨code, entries⟩ := by
  unfold generated at gen
  obtain ⟨⟨_, b⟩, build, gen⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨es, table, gen⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨bytes, linkEq, gen⟩ := Option.bind_eq_some_iff.mp gen
  have hg := succeeded build
  have he := succeeded table
  have hl := succeeded linkEq
  change some (_, _, _, _) = some (_, _, _, _) at gen
  simp only [Option.some.injEq, Prod.mk.injEq] at gen
  obtain ⟨cb, ce, cl, ck⟩ := gen
  have eq : bytes = code := ByteArray.ext (Array.toList_inj.mp cb)
  subst bytes
  have eq : es = entries := Array.toList_inj.mp ce
  subst es
  simp only [patchesOK, Bool.and_eq_true] at patch
  rw [← Array.toList_inj.mp cl, ← Array.toList_inj.mp ck] at patch
  have fixes : b.links.all (targetOK b code marks) = true := patch.1
  have scanned : boundaries code = .ok marks := by
    obtain ⟨ms, got, equal⟩ := Option.map_eq_some_iff.mp scan
    rw [succeeded got, Array.toList_inj.mp equal]
  have linked : checkedLink b entries = .ok code := by
    simp only [checkedLink, hl, ok_bind, scanned, fixes, patch.2, calls, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have valid : checkImage m ⟨code, entries⟩ = .ok ⟨code, entries⟩ := by
    cases h : checkImage m ⟨code, entries⟩ with
    | error msg => rw [h] at image; contradiction
    | ok result => exact congrArg Except.ok (checkImage_ok h).1.symm
  simp only [compile, hg, ok_bind, he, linked, valid]

#print axioms compile_stages

/-- Enumerate every E8 byte, even inside immediates. A certificate only
needs indexed checks at these positions. The decoder still determines
whether the byte is an opcode. -/
def candidateCalls (code : ByteArray) : List Nat :=
  (code.data.toList.zipIdx.filter fun pair => pair.1 == 0xe8).map Prod.snd

theorem directCalls_of_candidates {code : ByteArray} {entries : Array Nat}
    {marks : Array Bool} {xs : List Nat}
    (found : candidateCalls code = xs)
    (ok : xs.all (directOK code marks entries) = true) :
    directCallsOK code marks entries = true := by
  rw [directCallsOK, Array.all_eq_true_iff_forall_mem]
  intro i _
  by_cases opcode : code.data[i]? = some 0xe8
  · apply List.all_eq_true.mp ok
    rw [← found, candidateCalls]
    refine List.mem_map.mpr ⟨(0xe8, i), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    simpa only [List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList] using opcode
  · simp [directOK, opcode]

#print axioms directCalls_of_candidates

end LeanExe.X86.Native
