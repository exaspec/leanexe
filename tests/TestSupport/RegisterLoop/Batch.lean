module

public import TestSupport.RegisterLoop.Source
public import Library.Random.Lcg.Jump

@[expose] public section

namespace RegisterLoop

open Library.Random

theorem batch (x n a c : UInt64) (calls : Nat) :
    (fun y => repeatAffine y n a c)^[calls] x =
      (Lcg.affine a c)^[n.toNat * calls] x := by
  rw [Function.iterate_mul]
  exact congrArg (fun f : UInt64 → UInt64 => f^[calls] x) (funext fun y => iterate y n a c)

theorem checkBatch (x n : UInt64) (calls : Nat) (room : n.toNat * calls < 2^64) :
    (fun y => repeatAffine y n Lcg.multiplier Lcg.increment)^[calls] x =
      Lcg.jump (UInt64.ofNat (n.toNat * calls)) x := by
  rw [batch, Lcg.jump_eq, ← advance, iterate, UInt64.toNat_ofNat_of_lt' room]

#print axioms checkBatch

end RegisterLoop
