module

public import Library.Numerics.Poisson.Learned.Binary
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libpoissonlearned` writes `build/verified/libpoissonlearned.wasm`: the
file holds `encode compiled.module`, it decodes to the module of `compiled.bytes`, and its bytes are
a valid binary of a module with the properties `BinaryFacts`: validity, the complete exports with
distinct names, no imports, the entry's type, and the master and call theorems. -/

namespace Library.Numerics.Poisson.Learned.File

file_theorems libpoissonlearned compiled "../../../../build/verified/libpoissonlearned.wasm" from compiled.bytes

set_option maxRecDepth 200000 in
/-- The emitted file is a valid binary that encodes a module with the properties `BinaryFacts`. -/
theorem libpoissonlearned_binary :
    let bytes := binary_file% "../../../../build/verified/libpoissonlearned.wasm"
    Wasm.Encoding.Encodes Library.Numerics.Poisson.Learned.compiled.module bytes ∧
      Wasm.Encoding.ValidBinary bytes ∧
      Wasm.Encoding.Represents Library.Numerics.Poisson.Learned.BinaryFacts bytes :=
  Library.Numerics.Poisson.Learned.learnedPoisson_binary_of_encode libpoissonlearned_file

#print axioms libpoissonlearned_binary

end Library.Numerics.Poisson.Learned.File
