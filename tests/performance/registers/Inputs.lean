import TestSupport.RegisterLoop.Batch

open RegisterLoop Library.Random.Lcg

def main : IO Unit := do
  let seed : UInt64 := 0x42fae59bc10c708e
  for (n, count) in ([(0,131072),(1,131072),(16,65536),(256,8192),(4096,512),
                       (65536,32),(1048576,2)] : List (UInt64 × UInt64)) do
    let once := jump n seed
    let last := jump (n * count) seed
    IO.println s!"{count} {seed} {n} {multiplier} {increment} {once} {last}"
  let max : UInt64 := 0xffffffffffffffff
  for (x, a, c) in [(max,max,max),(max,0,1),(0,1,max),(seed,2,0),(max,1,1),
                    (1,2,1),(0,0,0),(seed,max,seed)] do
    for n in ([0,1,2,31,64,257] : List UInt64) do
      let value := repeatAffine x n a c
      IO.println s!"1 {x} {n} {a} {c} {value} {value}"
