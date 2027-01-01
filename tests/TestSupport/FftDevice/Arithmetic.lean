module

public import TestSupport.FftDevice.Radix
public import TestSupport.FftVector.Invariant

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector

def offset (i : Nat) := UInt64.ofNat i * 16

structure Dest (p q : Nat) (l : Local) : Prop where
  first : l.r64 19 = some (.ptr 3 (offset p))
  second : l.r64 20 = some (.ptr 3 (offset q))

structure Loaded (p q : Nat) (a b t : C) (l : Local) : Prop extends Dest p q l where
  ar : l.r64 21 = some (.word a.1.toBits)
  ai : l.r64 22 = some (.word a.2.toBits)
  br : l.r64 23 = some (.word b.1.toBits)
  bi : l.r64 24 = some (.word b.2.toBits)
  tr : l.r64 25 = some (.word t.1.toBits)
  ti : l.r64 26 = some (.word t.2.toBits)

structure Calculated (p q : Nat) (x y : C) (l : Local) : Prop extends Dest p q l where
  xr : l.r64 33 = some (.ofResult x.1.toBits)
  xi : l.r64 34 = some (.ofResult x.2.toBits)
  yr : l.r64 35 = some (.ofResult y.1.toBits)
  yi : l.r64 36 = some (.ofResult y.2.toBits)

theorem compute_runs {s : Shape} {o : Oracle} {l : Local} {p q : Nat} {a b t : C}
    (h : Loaded p q a b t l) (hr : l.returned = false) :
    Runs s o l compute (Calculated p q (upper a b t) (lower a b t)) := by
  unfold compute
  refine Runs.f64 (x := b.1) (y := t.1) hr (Local.f64_of_word h.br) (Local.f64_of_word h.tr) ?_
  refine Runs.f64 (x := b.2) (y := t.2) hr (Local.f64_of_word h.bi) (Local.f64_of_word h.ti) ?_
  refine Runs.f64 (x := b.2) (y := t.1) hr (Local.f64_of_word h.bi) (Local.f64_of_word h.tr) ?_
  refine Runs.f64 (x := b.1) (y := t.2) hr (Local.f64_of_word h.br) (Local.f64_of_word h.ti) ?_
  refine Runs.f64 (x := b.1*t.1) (y := b.2*t.2) hr
    (Local.f64_of_result rfl) (Local.f64_of_result rfl) ?_
  refine Runs.f64 (x := b.2*t.1) (y := b.1*t.2) hr
    (Local.f64_of_result rfl) (Local.f64_of_result rfl) ?_
  let re := b.1*t.1 + b.2*t.2
  let im := b.2*t.1 - b.1*t.2
  refine Runs.f64 (x := a.1) (y := re) hr (Local.f64_of_word h.ar) (Local.f64_of_result rfl) ?_
  refine Runs.f64 (x := a.2) (y := im) hr (Local.f64_of_word h.ai) (Local.f64_of_result rfl) ?_
  refine Runs.f64 (x := a.1) (y := re) hr (Local.f64_of_word h.ar) (Local.f64_of_result rfl) ?_
  refine Runs.f64 (x := a.2) (y := im) hr (Local.f64_of_word h.ai) (Local.f64_of_result rfl) ?_
  exact Runs.nil hr ⟨⟨h.first,h.second⟩,rfl,rfl,rfl,rfl⟩

#print axioms compute_runs

end Library.Numerics.Fourier.Fft.Radix
