import TestSupport.Translation

open Wasm LeanExe.Pipeline Verified.Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def supplied : ByteArray := binary_file% "output.wasm"
def altered : ByteArray := binary_file% "altered.wasm"
def renamed : ByteArray := binary_file% "renamed.wasm"

theorem bodyDiffers :
    Encoding.programInto (body_in% "output.wasm" "xorArray") [] ≠
    Encoding.programInto (body_in% "altered.wasm" "xorArray") [] := by decide +kernel

private theorem distinct {src m : Module} {a b : ByteArray}
    (h : Artifact src m a) (ne : a.data.toList ≠ b.data.toList) : ¬ Artifact src m b := by
  intro other
  exact ne (congrArg (fun bytes : ByteArray => bytes.data.toList)
    (Except.ok.inj (h.encoded.symm.trans other.encoded)))

theorem rejected {src m : Module} (h : Artifact src m supplied) :
    ¬ Artifact src m altered ∧ ¬ Artifact src m renamed :=
  ⟨distinct h (by decide +kernel), distinct h (by decide +kernel)⟩

#print axioms bodyDiffers
#print axioms rejected
