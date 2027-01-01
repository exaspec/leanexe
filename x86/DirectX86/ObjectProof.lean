module

public import DirectX86.Object

@[expose] public section

open X86 X86.Decode

namespace LeanExe.X86.Native

/-- A partition of an entire text section into unambiguous instructions
of the target dialect. The linker checks the bytes after all patching. -/
inductive Decoded : List Byte → Prop
  | nil : Decoded []
  | cons {chunk tail : List Byte} {i : Instr} (nonempty : chunk ≠ [])
      (instruction : decodeBytes dialect chunk = some i) (rest : Decoded tail) :
      Decoded (chunk ++ tail)

def suffix (bytes : ByteArray) (pos : Nat) : List Byte :=
  (bytes.data.toList.drop pos).map UInt8.toBitVec

theorem scanOne_ok {p : Parser Instr} {bytes : ByteArray} {pos next : Nat}
    (h : scanOne p bytes pos = some next) :
    ∃ chunk i, suffix bytes pos = chunk ++ suffix bytes next ∧
      pos + chunk.length = next ∧ p.run chunk = some i := by
  induction p generalizing pos with
  | ret i =>
    simp only [scanOne, Option.some.injEq] at h
    subst next
    exact ⟨[], i, rfl, rfl, rfl⟩
  | next k ih =>
    rw [scanOne] at h
    split at h
    next lt =>
      obtain ⟨chunk, i, he, hl, hi⟩ := ih bytes[pos].toBitVec h
      refine ⟨bytes[pos].toBitVec :: chunk, i, ?_, ?_, hi⟩
      · rw [List.cons_append, ← he]
        have lt' : pos < bytes.data.toList.length := by simpa using lt
        unfold suffix
        rw [List.drop_eq_getElem_cons lt', List.map_cons, Array.getElem_toList]
        rfl
      · simp only [List.length_cons]
        omega
    next => contradiction
  | _ => simp [scanOne] at h

theorem suffix_end (bytes : ByteArray) : suffix bytes bytes.size = [] := by
  simp [suffix]

/-- A real instruction begins here. Both the bytes before it and those
after it partition into Rattle instructions. The end of text is excluded. -/
def Starts (text : List Byte) (offset : Nat) : Prop :=
  ∃ pre chunk tail i, text = pre ++ (chunk ++ tail) ∧ pre.length = offset ∧
    Decoded pre ∧ chunk ≠ [] ∧ decodeBytes dialect chunk = some i ∧ Decoded tail

theorem walk_starts {bytes : ByteArray} {fuel pos : Nat} {marks result : Array Bool}
    (h : walk bytes fuel pos marks = .ok result) :
    Decoded (suffix bytes pos) ∧ ∀ j, marks[j]? ≠ some true → result[j]? = some true →
      ∃ k, pos + k = j ∧ Starts (suffix bytes pos) k := by
  induction fuel generalizing pos marks with
  | zero =>
    rw [walk] at h
    split at h
    next eq =>
      cases h
      rw [eq, suffix_end]
      exact ⟨.nil, fun _ n y => (n y).elim⟩
    next => contradiction
  | succ fuel ih =>
    rw [walk] at h
    split at h
    next eq =>
      cases h
      rw [eq, suffix_end]
      exact ⟨.nil, fun _ n y => (n y).elim⟩
    next =>
      split at h
      next => contradiction
      next nextPos hs =>
        split at h
        next => contradiction
        next gt =>
          obtain ⟨chunk, i, he, hl, hi⟩ := scanOne_ok hs
          have nz : chunk ≠ [] := by
            intro e
            rw [e, List.length_nil] at hl
            omega
          obtain ⟨rest, starts⟩ := ih h
          rw [he]
          refine ⟨.cons (i := i) nz hi rest, ?_⟩
          intro j before after
          by_cases eq : pos = j
          · exact ⟨0, by omega, [], chunk, _, i, rfl, rfl, .nil, nz, hi, rest⟩
          have off : (marks.setIfInBounds pos true)[j]? ≠ some true := by
            rwa [Array.getElem?_setIfInBounds_ne eq]
          obtain ⟨k, hk, pre, inst, tail, op, htext, len, hp, hn, hop, ht⟩ :=
            starts j off after
          refine ⟨chunk.length + k, by omega, chunk ++ pre, inst, tail, op,
            ?_, by simp [len], .cons (i := i) nz hi hp, hn, hop, ht⟩
          rw [htext, List.append_assoc]

theorem walk_ok {bytes : ByteArray} {fuel pos : Nat} {marks result : Array Bool}
    (h : walk bytes fuel pos marks = .ok result) : Decoded (suffix bytes pos) :=
  (walk_starts h).1

theorem boundaries_starts {bytes : ByteArray} {marks : Array Bool}
    (h : boundaries bytes = .ok marks) {pos : Nat} (hit : marked marks pos = true) :
    Starts (bytes.data.toList.map UInt8.toBitVec) pos := by
  obtain ⟨k, eq, start⟩ := (walk_starts h).2 pos
    (by simp [Array.getElem?_replicate]) (beq_iff_eq.mp hit)
  rw [Nat.zero_add] at eq
  subst pos
  exact start

theorem boundaries_ok {bytes : ByteArray} {marks : Array Bool}
    (h : boundaries bytes = .ok marks) : Decoded (bytes.data.toList.map UInt8.toBitVec) :=
  walk_ok h

private theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- A recorded fixup has four bytes in the final text. Interpreting them
as a signed little-endian displacement from the next instruction gives
the assigned label, which begins an instruction. -/
def Fixups (s : Builder) (bytes : ByteArray) : Prop :=
  ∀ p l, (p, l) ∈ s.links → ∃ pos, s.labels[l]? = some (some pos) ∧
    p + 4 ≤ bytes.size ∧ relativeTarget bytes p = (pos : Int) ∧
    Starts (bytes.data.toList.map UInt8.toBitVec) pos

theorem checkedLink_checks {s : Builder} {bytes : ByteArray} {entries : Array Nat}
    (h : checkedLink s entries = .ok bytes) :
    ∃ marks, boundaries bytes = .ok marks ∧
      s.links.all (targetOK s bytes marks) = true ∧
      entries.all (marked marks) = true ∧ directCallsOK bytes marks entries = true := by
  unfold checkedLink at h
  obtain ⟨code, _, h⟩ := bind_ok h
  obtain ⟨marks, hb, h⟩ := bind_ok h
  cases hf : s.links.all (targetOK s code marks) <;> rw [hf] at h
  · contradiction
  cases he : entries.all (marked marks) <;> rw [he] at h
  · contradiction
  cases hc : directCallsOK code marks entries <;> rw [hc] at h
  · contradiction
  have eq : code = bytes := Except.ok.inj h
  clear h
  subst bytes
  exact ⟨marks, hb, hf, he, hc⟩

theorem checkedLink_ok {s : Builder} {bytes : ByteArray} {entries : Array Nat}
    (h : checkedLink s entries = .ok bytes) :
    Decoded (bytes.data.toList.map UInt8.toBitVec) ∧ Fixups s bytes ∧
      ∀ pos ∈ entries, Starts (bytes.data.toList.map UInt8.toBitVec) pos := by
  obtain ⟨marks, hb, hf, he, _⟩ := checkedLink_checks h
  refine ⟨boundaries_ok hb, ?_, fun pos mem =>
    boundaries_starts hb (Array.all_eq_true_iff_forall_mem.mp he pos mem)⟩
  intro p l mem
  have ok := Array.all_eq_true_iff_forall_mem.mp hf (p, l) mem
  simp only [targetOK] at ok
  split at ok
  next pos label =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨pos, label, ok.1.1, ok.1.2, boundaries_starts hb ok.2⟩
  next => contradiction

theorem checkedLink_decoded {s : Builder} {bytes : ByteArray}
    (h : checkedLink s = .ok bytes) : Decoded (bytes.data.toList.map UInt8.toBitVec) :=
  (checkedLink_ok h).1

private theorem image_checks {m : Wasm.Module} {before image : Image}
    (h : checkImage m before = .ok image) :
    before = image ∧ scalarModule m = true ∧
    (∀ i, i < m.imports.length → image.importOK i = true) ∧
    (∀ item ∈ m.funcs.zipIdx, image.functionOK m item = true) := by
  unfold checkImage at h
  split at h
  · contradiction
  rename_i scalar
  split at h
  · contradiction
  rename_i imports
  split at h
  · contradiction
  rename_i bodies
  cases h
  have yes (b : Bool) (h : ¬ (!b) = true) : b = true := by cases b <;> trivial
  exact ⟨rfl, yes _ scalar, fun i lt => List.all_eq_true.mp (yes _ imports) i (List.mem_range.mpr lt),
    List.all_eq_true.mp (yes _ bodies)⟩

theorem checkImage_ok {m : Wasm.Module} {before image : Image}
    (h : checkImage m before = .ok image) :
    before = image ∧
    (∀ i, i < m.imports.length → image.importOK i = true) ∧
    (∀ item ∈ m.funcs.zipIdx, image.functionOK m item = true) :=
  ⟨(image_checks h).1, (image_checks h).2.2⟩

private theorem compile_ok {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) :
    scalarModule m = true ∧
    (∀ i, i < m.imports.length → image.importOK i = true) ∧
    (∀ item ∈ m.funcs.zipIdx, image.functionOK m item = true) := by
  unfold compile at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  exact (image_checks h).2

theorem compile_scalar {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) : scalarModule m = true :=
  (compile_ok h).1

#print axioms compile_scalar

theorem compile_checks {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) :
    (∀ i, i < m.imports.length → image.importOK i = true) ∧
    (∀ item ∈ m.funcs.zipIdx, image.functionOK m item = true) :=
  (compile_ok h).2

theorem compile_imports {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) :
    ∀ i, i < m.imports.length → image.importOK i = true :=
  (compile_checks h).1

theorem compile_link {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) :
    ∃ b, (generate m depth).run
        { labels := Array.replicate (m.imports.length + m.funcs.length) none } = .ok ((), b) ∧
      entryOffsets b (m.imports.length + m.funcs.length) = .ok image.entries ∧
      checkedLink b image.entries = .ok image.code := by
  unfold compile at h
  obtain ⟨⟨_, b⟩, gen, h⟩ := bind_ok h
  obtain ⟨entries, he, h⟩ := bind_ok h
  obtain ⟨code, hc, h⟩ := bind_ok h
  have eq : Image.mk code entries = image := (checkImage_ok h).1
  subst image
  exact ⟨b, gen, he, hc⟩

theorem compile_control {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) :
    ∃ b, (generate m depth).run
        { labels := Array.replicate (m.imports.length + m.funcs.length) none } = .ok ((), b) ∧
      entryOffsets b (m.imports.length + m.funcs.length) = .ok image.entries ∧
      Decoded (image.code.data.toList.map UInt8.toBitVec) ∧ Fixups b image.code ∧
      ∀ pos ∈ image.entries, Starts (image.code.data.toList.map UInt8.toBitVec) pos := by
  obtain ⟨b, gen, he, hc⟩ := compile_link h
  exact ⟨b, gen, he, checkedLink_ok hc⟩

theorem compile_decoded {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) : Decoded (image.code.data.toList.map UInt8.toBitVec) := by
  obtain ⟨_, _, _, decoded, _⟩ := compile_control h
  exact decoded

#print axioms compile_control

/-- A successful object is generated from the module decoded from these
exact bytes. Its complete text, including prologues and import stubs,
partitions into instructions accepted by Rattle without decoder choices. -/
theorem Object.compileObject_decoded {src obj : ByteArray}
    (h : Object.compileObject src = .ok obj) :
    ∃ m image info, Wasm.Encoding.decode src = .ok m ∧ compile m = .ok image ∧
      Object.describe m image = .ok info ∧ obj = Object.elf image.code info ∧
      Decoded (image.code.data.toList.map UInt8.toBitVec) := by
  unfold Object.compileObject at h
  obtain ⟨⟨m, image⟩, hw, h⟩ := bind_ok h
  obtain ⟨info, hd, hout⟩ := bind_ok h
  unfold fromWasm at hw
  obtain ⟨parsed, hp, hw⟩ := bind_ok hw
  obtain ⟨built, hc, hw⟩ := bind_ok hw
  have eq : (parsed, built) = (m, image) := Except.ok.inj hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine ⟨_, _, _, ?_, hc, hd, (Except.ok.inj hout).symm, compile_decoded hc⟩
  cases he : Wasm.Encoding.decode src with
  | error e => simp [he, Except.mapError] at hp
  | ok x => simpa [he, Except.mapError] using hp

#print axioms Object.compileObject_decoded

end LeanExe.X86.Native
