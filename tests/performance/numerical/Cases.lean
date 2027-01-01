import Demos.Gpt32.Program
import TestSupport.Host

open TestSupport.Host

private def words (xs : Array Float32) := xs.toList.map fun f => f.toBits.toUInt64

private def sample (n salt : Nat) : Array Float32 :=
  Array.ofFn (n := n) fun i =>
    let u := UInt64.ofNat ((53 * i.val + salt) % 127)
    (u.toFloat32 - 63.0) / 19.0

private def matrix (k m : Nat) : IO Unit := do
  let x := sample k 3
  let w := sample (k*m) 7
  let b := sample m 23
  let y := Demos.Gpt32.linear32 x w b k.toUInt64 m.toUInt64
  line "gpt32" "linear32" "array-u64"
    [arrU (words x), arrU (words w), arrU (words b), u k.toUInt64, u m.toUInt64] (arrOut (words y))

private def norm (x : Array Float32) (nf : Float32) : IO Unit := do
  let d := x.size.toUInt64
  let g := sample x.size 11
  let b := sample x.size 27
  let y := Demos.Gpt32.layerNorm32 x g b d nf
  line "gpt32" "layerNorm32" "array-u64"
    [arrU (words x), arrU (words g), arrU (words b), u d, s!"f32:{nf.toBits}"] (arrOut (words y))

def main : IO Unit := do
  for (k, m) in [(0, 0), (0, 5), (3, 0), (1, 1), (3, 5), (4, 2), (13, 7), (9, 32), (8, 65)] do
    matrix k m
  for n in [0, 1, 2, 3, 13, 64, 127, 257] do
    norm (sample n 5) n.toUInt64.toFloat32
  norm #[0.0, -0.0, Float32.ofBits 1, Float32.ofBits 0x80000001] 4.0
  norm #[1.0, 1.0, 1.0] 3.0
  norm (sample 7 1) 2.5
  for d in [536870912, 18446744073709551615] do
    let args := [arrU [], arrU [], arrU []]
    line "gpt32" "layerNorm32" "array-u64" (args ++ [u d, "f32:0"]) "trap"
    line "gpt32" "linear32" "array-u64" (args ++ [u 1, u d]) "trap"
