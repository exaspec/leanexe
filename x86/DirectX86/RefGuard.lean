module

public import DirectX86.RefAddress

/-! The child header must contain the magic tag and a count of one.
Either mismatch enters an unreachable instruction. Here both are known
to match, so neither trap stub runs. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def checkBranch : List UInt8 :=
  [0x48,0x8b,0x84,0x24,104,0,0,0, 0x85,0xc0, 0x0f,0x84,15,0,0,0]

def invalidChild (d : Nat) : List UInt8 :=
  [0xb8,1,0,0,0,0xe9] ++ Native.word d ++ jumpZero

def compareHeader (x : UInt64) (d : Nat) :=
  (pushLiteral x 14 ++ neBytes) ++ (checkBranch ++ invalidChild d)

def accepted (ws : Words) (x : UInt64) := put (put ws 14 x) 13 0

theorem header_guard {n : Nat} (ws : Words) (room : 15 ≤ n)
    {x : UInt64} (ok : literalOK x = true) (eq : ws 13 = x) (d : Nat) :
    Interval n ws (accepted ws x) (compareHeader x d) 11 := by
  have a := (push14 ws room ok).append (unequal13 _ room)
  have same : unequal (put ws 14 x) 13 = accepted ws x := by
    simp [unequal, accepted, put, neq, eq]
  rw [same] at a
  refine a.append (skip_if (i := 13) (by omega) rfl rfl ?_)
  rw [show (invalidChild d).length = 15 by simp [invalidChild, Native.word, Native.le, jumpZero]]
  decide +kernel

def magicBytes := (addrBytes 48 ++ loadBytes 13 0 0x1602) ++ compareHeader refMagic 0x15ba
def countBytes := (addrBytes 40 ++ loadBytes 13 0 0x152a) ++
  (setCount ++ compareHeader 1 0x14c2)

def afterMagic (ws : Words) := accepted (put (addressWords ws 48) 13 refMagic) refMagic
def afterCount (ws : Words) :=
  accepted (put (put (put (addressWords ws 40) 13 1) 1 1) 13 1) 1

theorem magic_length : magicBytes.length = 216 := by decide +kernel
theorem count_length : countBytes.length = 248 := by decide +kernel

theorem magic_read {α : Type} (m : Wasm.Module) (st : Wasm.Store α) (ws : Words)
    {n : Nat} (room : 15 ≤ n) (fits : st.mem.pages ≤ 65536)
    (safe : (headerAddress ws 48).toNat + 8 ≤ st.mem.pages * 65536)
    (tag : st.mem.read64 (headerAddress ws 48 + 0) = refMagic) :
    Reads n ws (afterMagic ws) magicBytes 34 (sum (headerAddress ws 48) 0)
      st.mem.pages refMagic 5753 := by
  have addr := header_address ws room literals.1
  have load : Runs (loadBytes 13 0 0x1602) failure 13 0 0x1602 := run (by decide +kernel)
  let y := st.mem.read64 (headerAddress ws 48 + 0)
  have tail := header_guard (put (addressWords ws 48) 13 y) room literals.2.2.1 tag 0x15ba
  have res := across (a := headerAddress ws 48) m st addr load rfl tail
    (by omega) rfl fits safe
  simp only [y, tag, show (addrBytes 48).length = 79 from rfl] at res
  exact res

theorem count_read {α : Type} (m : Wasm.Module) (st : Wasm.Store α) (ws : Words)
    {n : Nat} (room : 15 ≤ n) (fits : st.mem.pages ≤ 65536)
    (safe : (headerAddress ws 40).toNat + 8 ≤ st.mem.pages * 65536)
    (one : st.mem.read64 (headerAddress ws 40 + 0) = 1) :
    Reads n ws (afterCount ws) countBytes 38 (sum (headerAddress ws 40) 0)
      st.mem.pages 1 5537 := by
  have addr := header_address ws room literals.2.1
  have load : Runs (loadBytes 13 0 0x152a) failure 13 0 0x152a := run (by decide +kernel)
  let y := st.mem.read64 (headerAddress ws 40 + 0)
  have save := count_store (put (addressWords ws 40) 13 y) room
  have tail := save.append (header_guard _ room literals.2.2.2 one 0x14c2)
  have res := across (a := headerAddress ws 40) m st addr load rfl tail
    (by omega) rfl fits safe
  simp only [y, one, show (addrBytes 40).length = 79 from rfl] at res
  exact res

#print axioms header_guard
#print axioms magic_read
#print axioms count_read

end LeanExe.X86.Loop
