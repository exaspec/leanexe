module

public import DirectX86.Compiler
public import DirectX86.LinkedImage

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

theorem linked {src : ByteArray} {m : Wasm.Module} {obj exe : Link.Disk}
    (files : Link.Artifacts src m obj exe) (fits : obj.size < 2^64)
    (valid : Encoding.Spec.Validity.Module m) (built : Object.compileObject src = .ok obj.contents) :
    Implements m (Link.linkedImage obj exe) := by
  obtain ⟨im,_,image,_,_,_,body⟩ := compiler_correct src obj.contents m valid files.decoded built
  have eq := Except.ok.inj (image.symm.trans (files.linkedImage_of_compile fits built).1)
  subst im
  exact @body

#print axioms linked

end LeanExe.X86.Execution.Sim
