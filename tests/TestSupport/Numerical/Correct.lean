module

public import TestSupport.Numerical.Program
public import TestSupport.Numerical.Fill

@[expose] public section

namespace Performance.Numerical

theorem normInto_eq (x g b : Array Float32) (d : UInt64) (nf : Float32)
    (dst : Array Float32) (size : dst.size = d.toNat) :
    normInto32 x g b d nf dst = Demos.Gpt32.layerNorm32 x g b d nf :=
  fill_one d dst (fun c => (x[c.toNat]! - (factors x d nf).1) *
    (factors x d nf).2 * g[c.toNat]! + b[c.toNat]!) size

theorem norm_eq : layerNorm32 = Demos.Gpt32.layerNorm32 := by
  funext x g b d nf
  exact normInto_eq x g b d nf _ (LeanExe.Dialect.build_size d _)

private theorem dot_pair (x w : Array Float32) (k m c r : UInt64) :
    (LeanExe.loop k ((0.0 : Float32), (0.0 : Float32)) fun i s =>
      let t := x[i.toNat]!
      let base := i * m
      (s.1 + t * w[(base + c).toNat]!, s.2 + t * w[(base + r).toNat]!)) =
    (LeanExe.loop k 0.0 (fun i acc => acc + x[i.toNat]! * w[(i * m + c).toNat]!),
     LeanExe.loop k 0.0 (fun i acc => acc + x[i.toNat]! * w[(i * m + r).toNat]!)) :=
  loop_pair k 0.0 0.0 (fun i acc => acc + x[i.toNat]! * w[(i * m + c).toNat]!)
    (fun i acc => acc + x[i.toNat]! * w[(i * m + r).toNat]!)

theorem linearInto_eq (x w b : Array Float32) (k m : UInt64)
    (dst : Array Float32) (size : dst.size = m.toNat) :
    linearInto32 x w b k m dst = Demos.Gpt32.linear32 x w b k m := by
  unfold linearInto32 Demos.Gpt32.linear32
  simp only [dot_pair]
  exact fill_two m dst (fun c => LeanExe.loop k 0.0
    (fun i acc => acc + x[i.toNat]! * w[(i * m + c).toNat]!) + b[c.toNat]!) size

theorem linear_eq : linear32 = Demos.Gpt32.linear32 := by
  funext x w b k m
  exact linearInto_eq x w b k m _ (LeanExe.Dialect.build_size m _)

#print axioms norm_eq
#print axioms normInto_eq
#print axioms linearInto_eq
#print axioms linear_eq

end Performance.Numerical
