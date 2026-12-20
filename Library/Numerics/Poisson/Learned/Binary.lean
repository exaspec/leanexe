module

public import Library.Numerics.Poisson.Learned.Master
public import Library.Numerics.Poisson.Learned.Validity
public import LeanExe.Encoding.Correctness

@[expose] public section

/-!
The properties of the bytes that encode the module.  For any bytes that `Wasm.Encoding.encode`
gives for `compiled.module`, `learnedPoisson_binary_of_encode` states that they are a valid binary
and that they encode a module that is valid, has exactly the listed exports of every kind with
distinct names, imports nothing, gives the entry `learnedPoisson` the stated type, and meets the
master theorem and the call theorem of `Master.lean`.  The module and its properties are stated
together under `Wasm.Encoding.Represents`, with `compiled.module` as the witness, so they concern
one module.  The file module `File.lean`, checked after the emission, instantiates the bytes with
those of `build/verified/libpoissonlearned.wasm`.
-/

namespace Library.Numerics.Poisson.Learned

/-- The properties of the module that the bytes encode. -/
def BinaryFacts (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧
    Wasm.Encoding.Spec.exports mod =
      [(0, "alloc", 0), (0, "release", 1), (0, "learnedPoisson", 144), (3, "allocCount", 2),
        (3, "freeCount", 3), (2, "memory", 0)] ∧
    ((Wasm.Encoding.Spec.exports mod).map (·.2.1)).Nodup ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[144]? =
      some { params := [.i64, .i64, .i64, .i64], results := [.i64, .i64, .f64, .f64, .f64] } ∧
    Verified.Master mod compiled.tables "learnedPoisson" compiled.learnedPoisson.bound
      (fun _ : Array Float × Array Float × Array Float × UInt64 => True)
      (fun x r => LearnedSpec x.1 x.2.1 x.2.2.1 x.2.2.2 r) ∧
    Verified.CallSpec mod compiled.tables 144
      (fun x : Array Float × Array Float × Array Float × UInt64 =>
        learnedPoisson x.1 x.2.1 x.2.2.1 x.2.2.2) compiled.learnedPoisson.bound

/-- **The encoded module.**  Bytes that encode `compiled.module` are a valid binary of a module with
the properties `BinaryFacts`. -/
theorem learnedPoisson_binary_of_encode {bytes : ByteArray}
    (h : Wasm.Encoding.encode compiled.module = .ok bytes) :
    Wasm.Encoding.Encodes compiled.module bytes ∧ Wasm.Encoding.ValidBinary bytes ∧
      Wasm.Encoding.Represents BinaryFacts bytes :=
  ⟨Wasm.Encoding.encode_correct compiled.module bytes h,
    Wasm.Encoding.encode_valid compiled.module bytes compiled.validity h,
    ⟨compiled.module, Wasm.Encoding.encode_correct compiled.module bytes h, compiled.validity,
      learnedPoisson_exports, learnedPoisson_exports_nodup, learnedPoisson_imports,
      learnedPoisson_type, learnedPoisson_master, learnedPoisson_call.2.1⟩⟩

end Library.Numerics.Poisson.Learned
