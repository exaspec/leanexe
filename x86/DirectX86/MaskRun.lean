module

public import DirectX86.MaskBranch

/-! Stack code for the mask calculation with a variable bit index. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def shiftBytes : List UInt8 :=
  [0x48,0x8b,0x84,0x24,104,0,0,0, 0x48,0x8b,0x8c,0x24,112,0,0,0,
   0x48,0xd3,0xe8, 0x48,0x89,0x84,0x24,104,0,0,0]

def neBytes : List UInt8 :=
  [0x48,0x8b,0x84,0x24,104,0,0,0, 0x48,0x8b,0x8c,0x24,112,0,0,0,
   0x48,0x39,0xc8, 0x0f,0x95,0xc0, 0x0f,0xb6,0xc0, 0x48,0x89,0x84,0x24,104,0,0,0]

def ifBytes : List UInt8 :=
  [0x48,0x8b,0x84,0x24,104,0,0,0, 0x85,0xc0, 0x0f,0x84,0xa5,3,0,0]

variable {n : Nat}

theorem shift13 (ws : Words) (room : 15 ≤ n) :
    Interval n ws (shiftedWords ws 13) shiftBytes 4 := by
  have ok : shiftOK (shiftBytes.map UInt8.toBitVec) 0 13 = true := by decide +kernel
  intro X start sp r v pre post code init
  apply shift_at init (show 13+1 < n by omega)
  simp only [shiftOK, Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  exact ⟨⟨⟨matches_inside a pre post, matches_inside b pre post⟩,
    matches_inside c pre post⟩, matches_inside d pre post⟩

theorem unequal13 (ws : Words) (room : 15 ≤ n) :
    Interval n ws (unequal ws 13) neBytes 6 := by
  have ok : unequalOK (neBytes.map UInt8.toBitVec) 0 13 = true := by decide +kernel
  intro X start sp r v pre post code init
  apply unequal_at init (show 13+1 < n by omega)
  simp only [unequalOK, Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  exact ⟨⟨⟨⟨⟨matches_inside a pre post, matches_inside b pre post⟩,
    matches_inside c pre post⟩, matches_inside d pre post⟩,
    matches_inside e pre post⟩, matches_inside f pre post⟩

def maskBytes := pushLocal 7 13 ++ pushLocal 9 14 ++ shiftBytes ++ pushLiteral 1 14 ++
  block .and 13 ++ pushLiteral 0 14 ++ neBytes

def masked (ws : Words) : Words :=
  let a := put ws 13 (ws 7)
  let b := put a 14 (ws 9)
  let c := put (shiftedWords b 13) 14 1
  let d := put c 13 (result .and (c 13) (c 14))
  unequal (put d 14 0) 13

def bit (x i : UInt64) := shifted x i &&& 1

theorem mask_value (ws : Words) :
    masked ws 13 = (neq (bit (ws 7) (ws 9)) 0).toUInt64 := rfl

theorem mask_run (ws : Words) (room : 15 ≤ n) :
    Interval n ws (masked ws) maskBytes 22 := by
  have a : Interval n ws (put ws 13 (ws 7)) (pushLocal 7 13) 2 :=
    Interval.fill (arg := .localWord 7) (show 7 < n by omega) (by omega) (by decide +kernel) rfl
  have b : Interval n (put ws 13 (ws 7)) (put (put ws 13 (ws 7)) 14 (ws 9))
      (pushLocal 9 14) 2 :=
    Interval.fill (arg := .localWord 9) (show 9 < n by omega) (by omega) (by decide +kernel) rfl
  have c := (a.append b).append (shift13 _ room)
  have d := c.append (Interval.fill (i := 14) (one := pushLiteral 1 14) (arg := .literal 1)
    trivial (by omega) (by decide +kernel) rfl)
  have e := d.append (Interval.binary (implements (op := .and) (pos := 13)
    (by decide +kernel)) (by omega))
  have f := e.append (Interval.fill (i := 14) (one := pushLiteral 0 14) (arg := .literal 0)
    trivial (by omega) (by decide +kernel) rfl)
  exact f.append (unequal13 _ room)

theorem unmarked (ws : Words) (room : 15 ≤ n) (arm : List UInt8) (len : arm.length = 933)
    (clear : bit (ws 7) (ws 9) = 0) :
    Interval n ws (masked ws) (maskBytes ++ (ifBytes ++ arm)) 25 := by
  refine (mask_run ws room).append (skip_if (i := 13) (by omega) ?_ rfl ?_)
  · rw [mask_value, clear]
    rfl
  · rw [len]
    decide +kernel

#print axioms mask_value
#print axioms mask_run
#print axioms unmarked

end LeanExe.X86.Loop
