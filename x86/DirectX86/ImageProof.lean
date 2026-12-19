module

public import DirectX86.ObjectFile

/-! A kernel equality on lists certifies the entire generated image.
Combine it with object reconstruction for compiler-to-file equality. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.X86.Native

def imageLists (m : Wasm.Module) : Option (List UInt8 × List Nat) :=
  (compile m).toOption.map fun im => (im.code.data.toList, im.entries.toList)

theorem exact_image {m : Wasm.Module} {o : Disk} {entries : Array Nat}
    (ok : imageLists m = some (o.bytes 64 (o.length 1), entries.toList)) :
    compile m = .ok ⟨o.text, entries⟩ := by
  unfold imageLists at ok
  cases h : compile m with
  | error e => rw [h] at ok; contradiction
  | ok im =>
    simp only [h, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ok
    have text : im.code = o.text := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [Disk.text, List.toList_data_toByteArray]
      exact ok.1
    have table : im.entries = entries := Array.toList_inj.mp ok.2
    rw [← text, ← table]

theorem Artifacts.exact {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (files : Artifacts src m o e) {entries : Array Nat} (table : o.entries = some entries)
    (image : compile m = .ok ⟨o.text, entries⟩) :
    Object.compileObject src = .ok o.contents := by
  apply files.compile_of_image
  intro other found
  rw [Option.some.inj (found.symm.trans table)]
  exact image

#print axioms exact_image
#print axioms Artifacts.exact

end LeanExe.X86.Link
