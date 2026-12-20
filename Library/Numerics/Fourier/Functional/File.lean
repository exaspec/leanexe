module

public import Library.Numerics.Fourier.Functional.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-fourierfunctional` writes `build/verified/fourierfunctional.wasm`: the
file holds `encode compiled.module` and decodes to the module of `compiled.bytes`
(`fourierfunctional_file`, `fourierfunctional_file_decode`); it is a valid WebAssembly binary
(`fourierfunctional_file_valid`); and the module that it decodes to is valid, has the complete
export list `exportList`, and satisfies the master statement of `layerFunctional`
(`fourierfunctional_file_master`). -/

namespace Library.Numerics.Fourier.Functional.File

open Library.Numerics.Fourier.Functional

file_theorems fourierfunctional compiled "../../../../build/verified/fourierfunctional.wasm"
  from compiled.bytes

theorem fourierfunctional_file_valid :
    Wasm.Encoding.ValidBinary (binary_file% "../../../../build/verified/fourierfunctional.wasm") :=
  Wasm.Encoding.encode_valid compiled.module _ compiled.validity fourierfunctional_file

theorem fourierfunctional_file_master :
    ∃ m, Wasm.Encoding.decode (binary_file% "../../../../build/verified/fourierfunctional.wasm") =
        .ok m ∧ Wasm.Encoding.Spec.Validity.Module m ∧ Wasm.Encoding.Spec.exports m = exportList ∧
      Verified.Master m compiled.tables "layerFunctional" (fun _ => 0) (fun _ : Input => True)
        LayerSpec :=
  ⟨compiled.module, fourierfunctional_file_decode, compiled.validity,
    fourierfunctional_interface.1, layerFunctional_master⟩

#print axioms fourierfunctional_file_valid
#print axioms fourierfunctional_file_master

end Library.Numerics.Fourier.Functional.File
