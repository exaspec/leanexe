module

public import LeanExe.FileNat

@[expose] public section

/-! Read the ELF with LeanExe's file elaborators. The length is essential
because appending zero bytes does not change the base-256 number. -/

namespace LeanExe.X86

open LeanExe.FileNat

def fileBytes (nb len : Nat) : List (BitVec 8) :=
  (List.range len).map fun i => (byteAt nb i).toBitVec

def fileOk (g : Option (List (BitVec 8))) (nb len : Nat) : Bool :=
  match g with
  | none => false
  | some bytes =>
    bytes.length == len && natOfBytesPaired (bytes.map UInt8.ofBitVec) == nb

theorem of_fileOk {g : Option (List (BitVec 8))} {nb len : Nat}
    (h : fileOk g nb len = true) : g = some (fileBytes nb len) := by
  cases g with
  | none => contradiction
  | some bytes =>
    simp only [fileOk, Bool.and_eq_true_iff, beq_iff_eq, natOfBytesPaired_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    apply congrArg some
    apply List.ext_getElem
    · simp [fileBytes]
    · intro i hi _
      have hlen : i < (bytes.map UInt8.ofBitVec).length := by simpa
      simp only [fileBytes, List.getElem_map, List.getElem_range,
        byteAt_natOfBytes _ _ hlen, UInt8.toBitVec_ofBitVec]

#print axioms of_fileOk

end LeanExe.X86
