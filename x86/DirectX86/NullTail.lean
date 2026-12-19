module

public import DirectX86.MaskEnter
public import DirectX86.LoopCompile

/-! A marked slot can contain a null reference. The second conditional
skips the reference-count update and rejoins the enclosing if. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def nullBranch : List UInt8 :=
  [0x48,0x8b,0x84,0x24,104,0,0,0, 0x85,0xc0, 0x0f,0x84,0x8b,2,0,0]

def nullPrefix := pushLiteral 0 14 ++ neBytes ++ nullBranch

def nullBytes (updateCode : List UInt8) := (nullPrefix ++ updateCode) ++ jumpZero

def checkedChild (ws : Words) := unequal (put ws 14 0) 13

theorem null_tail {n : Nat} (ws : Words) (room : 15 ≤ n)
    (updateCode : List UInt8) (len : updateCode.length = 651) (nil : ws 13 = 0) :
    Interval n ws (checkedChild ws) (nullBytes updateCode) 12 := by
  have a : Interval n ws (put ws 14 0) (pushLiteral 0 14) 2 :=
    Interval.fill (arg := .literal 0) trivial (by omega) (by decide +kernel) rfl
  have b : Interval n ws (checkedChild ws) (pushLiteral 0 14 ++ neBytes) 8 :=
    a.append (unequal13 _ room)
  have c : Interval n (checkedChild ws) (checkedChild ws) (nullBranch ++ updateCode) 3 := by
    apply skip_if (i := 13) (by omega) _ rfl
    · rw [len]
      decide +kernel
    · change (neq (ws 13) 0).toUInt64 = 0
      rw [nil]
      rfl
  rw [nullBytes, nullPrefix, List.append_assoc _ nullBranch]
  exact (b.append c).append (zero_jump _)

def nullTest (drop : Wasm.Program) : Wasm.Program :=
  [.constI64 0, .neI64, .iff 0 0 drop []]

theorem null_source {α : Type} (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (ps ls : List Wasm.Value) (drop : Wasm.Program) :
    Wasm.exec (fuel+1) m st ⟨ps, ls, [.i64 0]⟩ (nullTest drop) env =
      .Fallthrough st ⟨ps, ls, []⟩ := by
  simp only [nullTest, Wasm.exec, Wasm.execOne.eq_def, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

#print axioms null_tail
#print axioms null_source

end LeanExe.X86.Loop
