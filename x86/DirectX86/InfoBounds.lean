module

public import DirectX86.InfoDescribe
public import LeanExe.Encoding.Spec.Validity

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm

variable {m : Wasm.Module} {im : Image} {c : Contents}

theorem key_bounds (v : Encoding.Spec.Validity.Module m) (ng : m.globals.length < 256^8)
    {key : ExportKey} (mem : key ∈ exportKeys m) : key.2.1 ≤ 3 ∧ key.2.2 < 256^8 := by
  simp only [exportKeys, List.mem_append, List.mem_map] at mem
  rcases mem with ((⟨e, he, rfl⟩ | ⟨⟨s,j⟩, he, rfl⟩) | ⟨⟨s,j⟩, he, rfl⟩) | ⟨⟨s,j⟩, he, rfl⟩
  all_goals dsimp only
  · exact ⟨by decide, Nat.lt_trans (v.functionExports e he) (Nat.lt_trans v.functionCount (by decide))⟩
  · have h := (Encoding.Spec.Validity.tableProfile_valid v.shape).2 _ he
    change j < m.tables.length at h
    rcases v.shape.tables with empty | one
    · simp [empty] at h
    · exact ⟨by decide, Nat.lt_trans h (by rw [one]; decide)⟩
  · have h : j = 0 := (v.memoryExports _ he).1
    subst j
    exact ⟨by decide, by decide⟩
  · exact ⟨by decide, Nat.lt_trans (v.globalExports _ he) ng⟩

theorem Names.fits {key : ExportKey} {e : Export} (h : Names m key e)
    (bounds : key.2.1 ≤ 3 ∧ key.2.2 < 256^8) : e.Fits := by
  obtain ⟨_, kind, idx, globals⟩ := h
  refine ⟨idx ▸ bounds.2, by omega, ?_⟩
  split at globals
  · obtain ⟨g, ty, b, _, _, _, type, writable⟩ := globals
    rw [type, writable]
    exact ⟨Nat.lt_trans b.toNat_lt (by decide), by split <;> decide⟩
  · rw [globals.1, globals.2]
    decide

theorem Describes.fits (h : Describes m im c) (v : Encoding.Spec.Validity.Module m)
    (code : compile m = .ok im) (small : im.code.size < 256^8)
    (size : c.bytes.length < 256^8) : c.Fits := by
  refine ⟨h.limits.1, h.limits.2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, eq⟩ := related h.globals hx
    cases v.globals _ hg with
    | i32 n => cases eq; exact Nat.lt_trans n.toNat_lt (by decide)
    | i64 n => cases eq; exact n.toNat_lt
  · intro s hs
    obtain ⟨_, _, _, _, _, _, rfl, bound⟩ := related h.segments hs
    exact bound
  · intro f hf
    obtain ⟨j, _, hit, _⟩ := related h.functions hf
    exact Nat.lt_trans (compiled_entries code f.entry (Array.mem_iff_getElem?.mpr ⟨j, hit⟩)) small
  · intro e he
    obtain ⟨key, hk, spec⟩ := related h.exports he
    apply spec.fits (key_bounds v ?_ hk)
    simp only [Contents.bytes, List.length_append] at size
    rw [h.globals.length_eq]
    have := count_bound (encode := q) (by simp [q_length]) c.globals
    omega

theorem read_describe (v : Encoding.Spec.Validity.Module m) (code : compile m = .ok im)
    {info : ByteArray} (desc : describe m im = .ok info) (small : im.code.size < 256^8)
    (size : info.size < 256^8) :
    ∃ c, read.run info.data.toList = .ok (c, []) ∧ Describes m im c ∧ c.Fits := by
  obtain ⟨c, h, eq⟩ := describes desc
  have fits : c.bytes.length < 256^8 := by rw [← eq, Array.length_toList]; exact size
  have ok := h.fits v code small fits
  exact ⟨c, eq ▸ parse ok fits, h, ok⟩

theorem read_compiled {src obj : ByteArray} (v : Encoding.Spec.Validity.Module m)
    (decoded : Encoding.decode src = .ok m) (built : compileObject src = .ok obj)
    (size : obj.size < 2^64) :
    ∃ im info c, compile m = .ok im ∧ describe m im = .ok info ∧ obj = elf im.code info ∧
      read.run info.data.toList = .ok (c, []) ∧ Describes m im c ∧ c.Fits := by
  obtain ⟨im, info, code, desc, rfl, _⟩ := compiled_payload decoded built
  obtain ⟨small, fits⟩ := elf_fits im.code info size
  obtain ⟨c, parsed, h⟩ := read_describe v code desc small fits
  exact ⟨im, info, c, code, desc, rfl, parsed, h⟩

#print axioms read_compiled

end LeanExe.X86.Native.Object.Info
