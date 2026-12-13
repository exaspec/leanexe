module

public import Examples.Trees.Cases
public import Library.Numerics.LinearAlgebra.Float64.Program
public import TestSupport.Host

@[expose] public section

namespace TestSupport.LibraryExports

open TestSupport.Host Library.Trees.WordTree Library.Numerics.LinearAlgebra.Float64

/-- Exercise different strides for B and its transpose, and both empty reduction and empty output. -/
def matrices : IO Unit := do
  let a : List Float := [1, 2, 3, 4, 5, 6]
  let b : List Float := [7, 8, 9, 10, 11, 12]
  let out := fun (xs : Array Float) => arrOut (xs.toList.map Float.toBits)
  for (n, k, m) in ([(2, 3, 2), (3, 2, 3), (2, 0, 3), (0, 3, 2)] : List (UInt64 × UInt64 × UInt64)) do
    let v : List Float := [1, 0, -1]
    line "liblinalg64" "matVec" "array-u64" [arrF a, arrF v, u n, u k]
      (out (matVec a.toArray v.toArray n k))
    for (name, f) in [("matMul", matMul), ("matMulT", matMulT)] do
      line "liblinalg64" name "array-u64" [arrF a, arrF b, u n, u k, u m]
        (out (f a.toArray b.toArray n k m))
  for (x, y) in [([], []), ([1, -4], [0.5, 5]), (a, b)] do
    line "liblinalg64" "add" "array-u64" [arrF x, arrF y] (out (add x.toArray y.toArray))

/-- Empty, asymmetric and wrapping sums. Exercise insertion on both sides and at an existing key. -/
def trees : IO Unit := do
  let samples : List KeyTree := [.leaf, .node .leaf maxU .leaf,
    .node (.node .leaf 2 .leaf) 5 (.node (.node .leaf 6 .leaf) 9 .leaf),
    .node (.node .leaf 1 .leaf) maxU .leaf]
  for t in samples do
    let arg := s!"tree-u64:{Examples.Trees.KeyTree.describe t}"
    line "libtrees" "sum" "i64" [arg] (toString t.sum)
    line "libtrees" "height" "i64" [arg] (toString t.height)
    for x in [0, 5, 7, maxU] do
      line "libtrees" "insert" "tree-u64" [u x, arg] (Examples.Trees.KeyTree.describe (t.insert x))

end TestSupport.LibraryExports
