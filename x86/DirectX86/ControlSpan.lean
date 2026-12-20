module

public import DirectX86.ControlTransfer
public import DirectX86.LinearProgram
public import DirectX86.GuardCalc

/-! Use the production straight-line validator at any PC. The surrounding
text stays mapped across the checked interval. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

def sliceOK (text : List Byte) (off : Nat) (bytes : List UInt8) : Bool :=
  off ≤ text.length && (text.drop off).take bytes.length == bytes.map UInt8.toBitVec

variable {X : Setting} {base n off k h steps : Nat} {sp : U64} {text : List Byte}
  {a : IntRegs} {v : MachineView} {ws us : Words} {bytes : List UInt8}

theorem inside (body : Interval n ws us bytes steps) (ok : sliceOK text off bytes = true)
    (start : At X base text sp n ws off a v) :
    Path X (Arrived X base text sp n us (off+bytes.length) a v) a v := by
  simp only [sliceOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  have len : (text.take off).length = off := by simp [Nat.min_eq_left ok.1]
  have parts : text.take off ++ (bytes.map UInt8.toBitVec ++ (text.drop off).drop bytes.length) =
      text := by rw [← ok.2, List.take_append_drop, List.take_append_drop]
  have run := body X base sp a v (text.take off) ((text.drop off).drop bytes.length)
  dsimp only at run
  rw [parts, len] at run
  have done := run start
  cases steps with
  | zero => exact .done done
  | succ _ => exact .more done fun _ _ result => .done result

def frame (k h : Nat) (ws : Words) : Locals :=
  ⟨arguments k ws, [], Linear.values k ws h⟩

variable {α : Type} {m : Module} {host : HostEnv α} {st : Store α}
  {fuel : Nat} {p q : Program} {e : Linear.Effect} {Q : Post α}

theorem span (valid : Linear.analyze k n h p = some e)
    (ok : sliceOK text off e.code = true) (start : At X base text sp n ws off a v)
    (next : ∀ us b w, Arrived X base text sp n us (off+e.code.length) a v b w →
      Follows X (exec (fuel+1) m st (frame k e.height us) q host) Q b w) :
    Follows X (exec (fuel+1) m st (frame k h ws) (p ++ q) host) Q a v := by
  obtain ⟨us, flow⟩ := Linear.analyze_ok m valid ws
  have eq : exec (fuel+1) m st (frame k h ws) (p ++ q) host =
      exec (fuel+1) m st (frame k e.height us) q host := flow.wasm fuel st host q
  rw [eq]
  intro ends
  exact (inside flow.native ok start).bind fun b w post => next us b w post ends

theorem compare (ok : compareOK text off k = true) (room : k+1 < n)
    (start : At X base text sp n ws off a v)
    (next : ∀ b w, Arrived X base text sp n (compared ws k) (off+33) a v b w →
      Follows X (exec (fuel+1) m st
        ⟨arguments k ws, [], [.i32 (ge (ws k) (ws (k+1))) ]⟩ q host) Q b w) :
    Follows X (exec (fuel+1) m st (frame k 2 ws) (.geUI64 :: q) host) Q a v := by
  have eq : exec (fuel+1) m st (frame k 2 ws) (.geUI64 :: q) host =
      exec (fuel+1) m st ⟨arguments k ws, [], [.i32 (ge (ws k) (ws (k+1)))]⟩ q host := by
    rw [exec, execOne.eq_def]
    rfl
  rw [eq]
  intro ends
  exact .more (compare_at start room ok) fun b w post => next b w post ends

#print axioms inside
#print axioms span
#print axioms compare

end LeanExe.X86.Native.Control
