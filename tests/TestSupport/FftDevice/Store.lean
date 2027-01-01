module

public import TestSupport.FftDevice.Arithmetic
public import CodeLib.IEEE64.Roundoff

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector CodeLib.IEEE64

theorem aligned {i n : Nat} (h : i < n) (small : n ≤ 2^28) :
    wordAt (2*n) (offset i) 0 = some (2*i) ∧
    wordAt (2*n) (offset i) 8 = some (2*i+1) := by
  have addr : (offset i).toNat = i * 16 := by
    rw [offset, UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' (by change i < 2^64; omega)]
    change i * 16 % 2^64 = i * 16
    exact Nat.mod_eq_of_lt (by omega)
  simp only [wordAt, addr, UInt64.reduceToNat]
  constructor <;> rw [ite_eq_left (by omega)] <;> exact congrArg some (by omega)

def FinitePair (x : C) := Finite x.1.toBits ∧ Finite x.2.toBits

theorem store_word {l : Local} {r : Nat} {x : Float}
    (h : l.r64 r = some (.ofResult x.toBits)) (f : Finite x.toBits) :
    l.word r = some x.toBits := by
  apply Local.word_of
  simpa [Val64.ofResult, not_nan_of_finite f] using h

def changes (p q : Nat) (x y : C) : List Event :=
  [.write (2*p) x.1.toBits, .write (2*p+1) x.2.toBits,
   .write (2*q) y.1.toBits, .write (2*q+1) y.2.toBits]

theorem stores {s : Shape} {o : Oracle} {l : Local} {p q n : Nat} {x y : C}
    (h : Calculated p q x y l) (hr : l.returned = false)
    (fx : FinitePair x) (fy : FinitePair y)
    (count : s.sizes.length = 3) (size : s.outputSize = 2*n)
    (hp : p < n) (hq : q < n) (small : n ≤ 2^28) (evs : List Event) :
    Stmt.execList s o l evs savePair = (evs ++ changes p q x y, some l) := by
  obtain ⟨p0,p1⟩ := aligned hp small
  obtain ⟨q0,q1⟩ := aligned hq small
  have xr := store_word h.xr fx.1
  have xi := store_word h.xi fx.2
  have yr := store_word h.yr fy.1
  have yi := store_word h.yi fy.2
  simp [savePair, inst, Stmt.execList, Stmt.exec, Instr.exec, Res.andThen, hr, count, size,
    h.first, h.second, xr, xi, yr, yi, p0, p1, q0, q1, changes]

#print axioms stores

end Library.Numerics.Fourier.Fft.Radix
