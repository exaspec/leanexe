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

theorem walk_ok {bytes : ByteArray} {fuel pos : Nat} {marks result : Array Bool}
    (h : walk bytes fuel pos marks = .ok result) : Decoded (suffix bytes pos) := by
  induction fuel generalizing pos marks with
  | zero =>
    rw [walk] at h
    split at h
    next eq => rw [eq, suffix_end]; exact .nil
    next => contradiction
  | succ fuel ih =>
    rw [walk] at h
    split at h
    next eq => rw [eq, suffix_end]; exact .nil
    next =>
      split at h
      next => contradiction
      next nextPos hs =>
        split at h
        next => contradiction
        next gt =>
          obtain ⟨chunk, i, he, hl, hi⟩ := scanOne_ok hs
          rw [he]
          refine .cons (i := i) ?_ hi (ih h)
          intro e
          rw [e, List.length_nil] at hl
          omega

theorem boundaries_ok {bytes : ByteArray} {marks : Array Bool}
    (h : boundaries bytes = .ok marks) : Decoded (bytes.data.toList.map UInt8.toBitVec) :=
  walk_ok h

private theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, h⟩

theorem checkedLink_decoded {s : Builder} {bytes : ByteArray}
    (h : checkedLink s = .ok bytes) : Decoded (bytes.data.toList.map UInt8.toBitVec) := by
  unfold checkedLink at h
  obtain ⟨code, _, h⟩ := bind_ok h
  obtain ⟨marks, hb, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have eq : code = bytes := Except.ok.inj h
  subst bytes
  exact boundaries_ok hb

theorem compile_decoded {m : Wasm.Module} {depth : Nat} {image : Image}
    (h : compile m depth = .ok image) : Decoded (image.code.data.toList.map UInt8.toBitVec) := by
  unfold compile at h
  obtain ⟨⟨_, b⟩, _, h⟩ := bind_ok h
  obtain ⟨code, hc, h⟩ := bind_ok h
  obtain ⟨entries, _, h⟩ := bind_ok h
  have eq : Image.mk code entries = image := Except.ok.inj h
  subst image
  exact checkedLink_decoded hc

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
