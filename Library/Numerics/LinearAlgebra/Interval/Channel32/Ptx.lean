module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Compiled
public import Library.Numerics.LinearAlgebra.Interval.Channel32.Sound
public import Verified.PTX.Compile

@[expose] public section

/-!
The PTX kernel that `Verified.PTX.compile` translates from the reflected body of `chanAffine32`,
one thread per output word, and its launch theorem: under the PTX memory model a consistent
execution of a launch exists, and in every consistent execution no access of a thread is in a data
race, every thread ends, and the copy back reads the count followed by words that meet `Meets`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

open Verified.PTX (LaunchMeets)

def chanAffine32Ptx :=
  (Verified.PTX.compile (e := .word) compiled.chanAffine32.func.body).get (by decide +kernel)

def ptxChanAffine32Kernel : LeanExe.PTX.Module := chanAffine32Ptx.module

theorem chanAffine32_encoding : chanAffine32Ptx.encode = id := rfl

/-- The arguments of a launch: the four arrays and the four dimensions. -/
def chanAffine32Args (W b lo hi : Array Float32) (m n s t : UInt64) : List LeanExe.Source.Arg :=
  chanAffine32Ptx.args (.cons W (.cons b (.cons lo (.cons hi (.cons m (.cons n (.cons s
    (.cons t .nil))))))))

/-- **The launch.**  A launch of the kernel on the arrays `W`, `b`, `lo`, `hi` and the dimensions
`m`, `n`, `s`, `t`, with at least `size` threads in blocks of `block`, under the premises of
`Verified.PTX.Compiled.executions_eq`, meets `LaunchMeets`: a consistent execution exists, and in
every consistent execution no access of a thread is in a data race, every thread ends, and the copy
back reads `size` followed by the words `r` of `chanAffine32`; and those words meet `Meets`, so
each accepted output's ends contain its coordinate of `W z + b` for every `z` of its box. -/
theorem chanAffine32_launch (W b lo hi : Array Float32) (m n s t : UInt64) (size : ℕ)
    (fits : chanAffine32Ptx.spec.Fits (chanAffine32Args W b lo hi m n s t) size)
    (ys : Array UInt64) (hys : ys.size = size) (blocks block : ℕ) (hb : 0 < block)
    (hb32 : block < 2 ^ 32) (hbl : blocks < 2 ^ 32) (hcover : size ≤ blocks * block)
    (hthreads : blocks * block < 2 ^ 60) :
    LaunchMeets ptxChanAffine32Kernel (chanAffine32Args W b lo hi m n s t) size ys blocks block
        (chanAffine32 W b lo hi m n s t) ∧
      Meets W b lo hi m.toNat n.toNat s.toNat t.toNat (chanAffine32 W b lo hi m n s t) := by
  refine ⟨?_, chanAffine32_spec W b lo hi m n s t⟩
  have h := chanAffine32Ptx.executions_eq _
    (.cons W (.cons b (.cons lo (.cons hi (.cons m (.cons n (.cons s (.cons t .nil))))))))
    _ (compiled.chanAffine32.denote_eq W b lo hi m n s t) size fits ys hys blocks block hb hb32 hbl
    hcover hthreads
  rw [chanAffine32_encoding, Array.map_id] at h
  exact h

#print axioms chanAffine32_launch
#print axioms chanAffine32_spec
#print axioms chanAffine32_sound
#print axioms chanAffine32_status

end Library.Numerics.LinearAlgebra.Interval.Channel32
