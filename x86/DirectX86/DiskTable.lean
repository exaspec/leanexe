module

public import DirectX86.Descriptor
public import DirectX86.ObjectFile
public import DirectX86.EntryTable

/-! The entry table independently read from the object is strictly
increasing, and equals the compiler's table whenever the object agrees. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Native.Object

private def Valid (len : Nat) (es : Array Nat) : Prop :=
  (∀ v ∈ es, v < len) ∧ es.toList.Pairwise (· < ·) ∧
  ∀ v ∈ es, ∃ last, es.back? = some last ∧ v ≤ last

private theorem Valid.push {len v : Nat} {es : Array Nat} (good : Valid len es)
    (lt : v < len) (last : es.back?.all (· < v) = true) : Valid len (es.push v) := by
  have higher (w : Nat) (member : w ∈ es) : w < v := by
    obtain ⟨n, eq, le⟩ := good.2.2 w member
    simp [eq] at last
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x member
    rcases Array.mem_push.mp member with old | rfl
    · exact good.1 x old
    · exact lt
  · simp [List.pairwise_append, good.2.1]
    exact higher
  · intro x member
    refine ⟨v, by simp, ?_⟩
    rcases Array.mem_push.mp member with old | rfl
    · exact Nat.le_of_lt (higher x old)
    · exact Nat.le_refl _

private theorem obind {α β : Type} {x : Option α} {k : α → Option β} {b : β}
    (h : (x >>= k) = some b) : ∃ a, x = some a ∧ k a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem table_loop {len : Nat} {xs : List Nat} {initial final : Nat × Array Nat}
    {step : Nat → Nat × Array Nat → Option (ForInStep (Nat × Array Nat))}
    (run : forIn xs initial step = some final)
    (more : ∀ i a s, step i a = some s → Valid len a.2 →
      ∃ next, s = .yield next ∧ Valid len next.2)
    (base : Valid len initial.2) : Valid len final.2 := by
  induction xs generalizing initial with
  | nil =>
    rw [List.forIn_nil] at run
    cases Option.some.inj run
    exact base
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨s, hit, rest⟩ := obind run
    obtain ⟨next, rfl, nextValid⟩ := more x initial s hit base
    exact ih rest nextValid

theorem Disk.entries_valid {o : Disk} {es : Array Nat} (h : o.entries = some es) :
    Fits es ∧ es.toList.Pairwise (· < ·) ∧ ∀ v ∈ es, v < o.length 1 := by
  unfold entries at h
  obtain ⟨_, _, r⟩ := obind h
  obtain ⟨_, _, r⟩ := obind r
  obtain ⟨⟨p, out⟩, run, r⟩ := obind r
  obtain ⟨_, _, eq⟩ := obind r
  change some out = some es at eq
  cases eq
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  have good : Valid (o.length 1) es := by
    apply table_loop run
    · rintro i ⟨pos, values⟩ s step prior
      obtain ⟨_, _, rest⟩ := obind step
      obtain ⟨_, guardEq, done⟩ := obind rest
      cases Option.some.inj done
      simp [guard] at guardEq
      exact ⟨_, rfl, prior.push guardEq.1 guardEq.2⟩
    · simp [Valid]
  refine ⟨?_, good.2.1, good.1⟩
  intro v mem
  exact Nat.lt_trans (good.1 v mem) (Nat.mod_lt _ (by decide))

private theorem compiler_fits {m : Wasm.Module} {o : Disk} {es : Array Nat}
    (h : compile m = .ok ⟨o.text, es⟩) : Fits es := by
  obtain ⟨_, _, _, _, _, starts⟩ := compile_control h
  intro v mem
  obtain ⟨pre, chunk, tail, _, eq, plen, _, live, _⟩ := starts v mem
  have len := congrArg List.length eq
  simp only [List.length_map, List.length_append, Array.length_toList, plen] at len
  have size : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  have bound : o.length 1 < 256^8 := Nat.mod_lt _ (by decide)
  have pos : 0 < chunk.length := List.length_pos_iff.mpr live
  change o.text.size = v + _ at len
  omega

/-- Invert the complete object equality, including the table read
from the file. The compiler may generate any number of functions. -/
theorem Reconstructed.recover {m : Wasm.Module} {o : Disk} {code info : ByteArray}
    {entries : Array Nat} (layout : Reconstructed m o) (fits : o.size < 2^64)
    (image : compile m = .ok ⟨code, entries⟩)
    (description : describe m ⟨code, entries⟩ = .ok info)
    (object : o.contents = elf code info) :
    o.text = code ∧ o.entries = some entries ∧
    entries.toList.Pairwise (· < ·) ∧ info.data.toList = o.bytes (o.offset 2) (o.length 2) := by
  obtain ⟨es, data, found, len, described, packed, disk, _⟩ := layout
  have size : (elf o.text data).size < 2^64 := by
    rw [packed]
    simpa [Disk.contents, Disk.bytes] using fits
  obtain ⟨text, same⟩ := elf_injective size (packed.trans object)
  subst code info
  obtain ⟨words, sorted, _⟩ := Disk.entries_valid found
  have table := describe_entries described description len (compile_entries image).1
    words (compiler_fits image)
  change es = entries at table
  subst es
  exact ⟨rfl, found, sorted, disk⟩

/-- The two directions let file proofs move between exact object
equality and equality on the compiler's image without assuming that
the file decoder inverts the entry representation. -/
theorem Artifacts.compile_iff {m : Wasm.Module} {o e : Disk} {src : ByteArray}
    (files : Artifacts src m o e) (fits : o.size < 2^64) :
    compileObject src = .ok o.contents ↔
      ∃ entries, o.entries = some entries ∧ compile m = .ok ⟨o.text, entries⟩ := by
  constructor
  · intro h
    obtain ⟨⟨code, es⟩, info, image, desc, elfEq, _⟩ := compiled_payload files.decoded h
    obtain ⟨text, entries, _⟩ := files.layout.recover fits image desc elfEq
    subst code
    exact ⟨es, entries, image⟩
  · rintro ⟨entries, table, image⟩
    apply files.compile_of_image
    intro other found
    rw [Option.some.inj (found.symm.trans table)]
    exact image

#print axioms Disk.entries_valid
#print axioms Reconstructed.recover
#print axioms Artifacts.compile_iff

end LeanExe.X86.Link
