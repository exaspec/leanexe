module

public import DirectX86.NullTail
public import DirectX86.ReadsCompose

/-! Match the two levels of if in the Wasm interpreter, the linked
mask check, one guarded load, and both forward jumps for a null field. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {m : Wasm.Module} {s : Snapshot α} {n : Nat}

def Snapshot.nullRead (s : Snapshot α) : Snapshot α :=
  {s with
    ls := s.ls.set 9 (.i64 0)
    ws := checkedChild (reloaded (loaded s.skip.ws 0)).words}

theorem Indexed.nullRead (idx : Indexed s) : Indexed s.nullRead := by
  refine ⟨idx.params, by simp [Snapshot.nullRead, idx.locals], ?_, ?_⟩
  · change (s.ls.set 9 _)[8]? = some (.i64 (s.ws 9))
    simpa [List.getElem?_set] using idx.index
  · change (s.ls.set 9 _)[5]? = some (.i64 (s.ws 6))
    simpa [List.getElem?_set] using idx.width

theorem Indexed.marked (t : Snapshot α) (idx : Indexed s) (env : Wasm.HostEnv α)
    (child rest : Wasm.Program) (fuel : Nat)
    (mask : s.ls[6]? = some (.i64 (s.ws 7))) (setBit : bit (s.ws 7) (s.ws 9) ≠ 0)
    (runs : Wasm.exec fuel m s.st s.frame child env = .Fallthrough t.st t.frame) :
    Wasm.exec (fuel+1) m s.st s.frame (maskProgram child ++ rest) env =
      Wasm.exec (fuel+1) m t.st t.frame rest env := by
  have getMask : s.frame.get 7 = some (.i64 (s.ws 7)) := by
    simpa [Snapshot.frame, idx.params, idx.locals] using mask
  have getIndex : ({s.frame with values := .i64 (s.ws 7) :: s.frame.values} : Wasm.Locals).get 9 =
      some (.i64 (s.ws 9)) := by
    simpa [Snapshot.frame, idx.params, idx.locals] using idx.index
  unfold bit shifted at setBit
  simp only [maskProgram, List.cons_append, List.nil_append]
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [getMask]
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [getIndex]
  simp only [Wasm.exec, Wasm.execOne.eq_def]
  rw [ite_eq_left setBit, ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  rw [runs]
  rfl

def nullBody (drop : Wasm.Program) := maskProgram (readProgram ++ nullTest drop)

def nullCode (one two three rest : List UInt8) :=
  (maskPrefix ++ (one ++ two ++ three)) ++ nullBytes rest

theorem null_read {f : Native.Frame} {one two three updateCode : List UInt8}
    (idx : Indexed s) (mask : s.ls[6]? = some (.i64 (s.ws 7)))
    (setBit : bit (s.ws 7) (s.ws 9) ≠ 0)
    (read : ReadStep m f s.ps s.ls n s.skip.ws one two three)
    (len : updateCode.length = 651) (room : 16 ≤ n)
    (env : Wasm.HostEnv α) (fuel : Nat) (drop : Wasm.Program)
    (fits : s.st.mem.pages ≤ 65536)
    (safe : (loadIndex s.ws).toNat + 8 ≤ s.st.mem.pages * 65536)
    (nil : s.st.mem.read64 (loadIndex s.ws + 0) = 0) :
    (∀ rest, Wasm.exec (fuel+2) m s.st s.frame (nullBody drop ++ rest) env =
      Wasm.exec (fuel+2) m s.st s.nullRead.frame rest env) ∧
    Reads n (tested s.ws) s.nullRead.ws (nullCode one two three updateCode) 70
      (sum (loadIndex s.ws) 0) s.st.mem.pages 0 6201 := by
  have result := read.2 s.st env fuel (nullTest drop) fits safe
  have zeroWord : s.st.mem.read64 (loadIndex s.skip.ws + 0) = 0 := nil
  rw [zeroWord] at result
  constructor
  · intro rest
    exact Indexed.marked s.nullRead idx env _ rest (fuel+1) mask setBit
      (result.1.trans (null_source m fuel s.st env _ _ drop))
  · have before := marked (tested s.ws) (show 15 ≤ n by omega) setBit
    have last := null_tail (reloaded (loaded s.skip.ws 0)).words
      (show 15 ≤ n by omega) updateCode len rfl
    have all := (result.2.prepend before).append last
    rw [show maskPrefix.length = 171 from rfl, childDelta] at all
    exact all

#print axioms Indexed.marked
#print axioms null_read

end LeanExe.X86.Loop
