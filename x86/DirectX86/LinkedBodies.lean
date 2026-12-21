module

public import DirectX86.IntegerBodies
public import DirectX86.LinkedImage

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

theorem linked {src : ByteArray} {m : Wasm.Module} {obj exe : Link.Disk}
    (files : Link.Artifacts src m obj exe) (fits : obj.size < 2^64)
    (valid : Encoding.Spec.Validity.Module m) (built : Object.compileObject src = .ok obj.contents)
    (rules : BodyRules m (Link.linkedImage obj exe)) :
    Implements m (Link.linkedImage obj exe) := by
  obtain ⟨im,_,b,image,_,_,emit,table,link,_,origins⟩ :=
    Object.compiled_origins files.decoded built
  have eq := Except.ok.inj (image.symm.trans (files.linkedImage_of_compile fits built).1)
  subst im
  intro α
  exact implements_of_bodies (lab := b) ⟨valid,image,emit,table,link,origins⟩ rules

#print axioms linked

end LeanExe.X86.Execution.Sim
