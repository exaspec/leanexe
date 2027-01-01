module

public import Demos.Gpt32.Program

@[expose] public section

namespace Performance.Numerical

@[inline] def factors (x : Array Float32) (d : UInt64) (nf : Float32) : Float32 × Float32 :=
  let mean := LeanExe.loop d 0.0 (fun i acc => acc + x[i.toNat]!) / nf
  let var := LeanExe.loop d 0.0 (fun i acc =>
    let diff := x[i.toNat]! - mean
    acc + diff * diff) / nf
  (mean, 1.0 / (var + 0.00001).sqrt)

def layerNorm32 (x g b : Array Float32) (d : UInt64) (nf : Float32) : Array Float32 :=
  let s := factors x d nf
  LeanExe.build d fun c => (x[c.toNat]! - s.1) * s.2 * g[c.toNat]! + b[c.toNat]!

def normInto32 (x g b : Array Float32) (d : UInt64) (nf : Float32)
    (dst : Array Float32) : Array Float32 :=
  let s := factors x d nf
  LeanExe.loop d dst fun c out =>
    out.setIfInBounds c.toNat ((x[c.toNat]! - s.1) * s.2 * g[c.toNat]! + b[c.toNat]!)

@[inline] def linearInto32 (x w b : Array Float32) (k m : UInt64)
    (dst : Array Float32) : Array Float32 :=
  LeanExe.loop (m / 2 + m % 2) dst fun p a =>
    let c := 2 * p
    let r := if c + 1 < m then c + 1 else c
    let sums := LeanExe.loop k ((0.0 : Float32), (0.0 : Float32)) fun i s =>
      let t := x[i.toNat]!
      let base := i * m
      (s.1 + t * w[(base + c).toNat]!, s.2 + t * w[(base + r).toNat]!)
    let a := a.setIfInBounds c.toNat (sums.1 + b[c.toNat]!)
    a.setIfInBounds (c + 1).toNat (sums.2 + b[r.toNat]!)

def linear32 (x w b : Array Float32) (k m : UInt64) : Array Float32 :=
  linearInto32 x w b k m (LeanExe.build m fun _ => 0.0)

end Performance.Numerical
