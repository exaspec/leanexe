module

public import DirectX86.AcrossStore
public import DirectX86.RefGuard

/-! Write the old pending head to the count field, replace the head
with the child, and rejoin the loop at its increment. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def linkInputs := addrBytes 40 ++ pushLocal 2 14
def linkWords (ws : Words) := put (addressWords ws 40) 14 (ws 2)
def newPending (ws : Words) := put (put (linkWords ws) 13 (ws 10)) 2 (ws 10)
def linkSuffix := copyPending ++ jumpZero ++ jumpZero
def linkBytes := linkInputs ++ storeBytes 13 0 storeDelta ++ linkSuffix
def releaseBytes := magicBytes ++ countBytes ++ linkBytes

theorem link_length : linkBytes.length = 192 := by decide +kernel
theorem release_length : releaseBytes.length = 656 := by
  simp only [releaseBytes, List.length_append, magic_length, count_length, link_length]

theorem set_pending {α : Type} (m : Wasm.Module) (st : Wasm.Store α) (ws : Words)
    {n : Nat} (room : 15 ≤ n) (fits : st.mem.pages ≤ 65536)
    (safe : (headerAddress ws 40).toNat + 8 ≤ st.mem.pages * 65536) :
    Changes n ws (newPending ws) linkBytes 31 (sum (headerAddress ws 40) 0)
      st.mem.pages 1 (ws 2).toBitVec 5289 := by
  have load : Interval n (addressWords ws 40) (linkWords ws) (pushLocal 2 14) 2 :=
    Interval.fill (arg := .localWord 2) (show 2 < n by omega) (by omega) (by decide +kernel) rfl
  have start : Interval n ws (linkWords ws) linkInputs 13 :=
    (header_address ws room literals.2.1).append load
  have last : Interval n (linkWords ws) (newPending ws) linkSuffix 6 :=
    ((pending_copy _ room).append (zero_jump _)).append (zero_jump _)
  have steps := across_store (a := headerAddress ws 40) m st start pending_store
    (store_size ..) last (by omega) rfl fits safe 1
  rw [show linkInputs.length = 95 from rfl, storeDelta] at steps
  exact steps

#print axioms release_length
#print axioms set_pending

end LeanExe.X86.Loop
