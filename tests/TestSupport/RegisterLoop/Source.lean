module

public import Library.Random.Lcg.Program
public import Library.Random.Orbit.Basic

@[expose] public section

namespace RegisterLoop

open Library.Random

def repeatAffine (x n a c : UInt64) : UInt64 :=
  LeanExe.loop n x fun _ y => a * y + c

theorem iterate (x n a c : UInt64) :
    repeatAffine x n a c = (Lcg.affine a c)^[n.toNat] x :=
  Orbit.loop_eq_iterate (Lcg.affine a c) n x

theorem advance (x n : UInt64) :
    repeatAffine x n Lcg.multiplier Lcg.increment = Lcg.advance n x := rfl

end RegisterLoop
