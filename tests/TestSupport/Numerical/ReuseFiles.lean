module

public import TestSupport.Numerical.Sessions
public import LeanExe.CallGraph

@[expose] public section

open Wasm Verified.Memory LeanExe.Pipeline LeanExe.Optimization

namespace Performance.Numerical.Resident

def optimized := Recipe.aggressive.output reuse.module

def Specifications (m : Module) : Prop :=
  (∀ (x g b z : Vec) (d : UInt64) (nf : Float32), z.size = d.toNat →
    limit x g b z.size 1 ≤ 65536 * 65535 →
    Session m 2 x g b z d (.f32 nf.toBits) (Demos.Gpt32.layerNorm32 x g b d nf)) ∧
  (∀ (x w b z : Vec) (k n : UInt64), z.size = n.toNat →
    limit x w b z.size 1 ≤ 65536 * 65535 →
    Session m 3 x w b z k (.i64 n) (Demos.Gpt32.linear32 x w b k n))

def Checked (bytes : ByteArray) : Prop :=
  ∃ m : Module, Wasm.Encoding.decode bytes = .ok m ∧
    m.exports.find? (·.name == "alloc") = some { name := "alloc", funcIdx := 0 } ∧
    m.exports.find? (·.name == "normInto32") = some { name := "normInto32", funcIdx := 2 } ∧
    m.exports.find? (·.name == "linearInto32") = some { name := "linearInto32", funcIdx := 3 } ∧
    Specifications m

def Leaves (m : Module) : Prop :=
  3 < m.funcs.length ∧ LeanExe.CallGraph.callsIn m.funcs[2]!.body = [] ∧
    LeanExe.CallGraph.callsIn m.funcs[3]!.body = []

theorem checked {m : Module} {bytes : ByteArray} (file : Artifact reuse.module m bytes) :
    Checked bytes := by
  have eq := file.equivalent
  have exports : m.exports = reuse.module.exports := by rw [← eq.metadata]
  refine ⟨m, file.decoded, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exports]; rfl
  · rw [exports]; rfl
  · rw [exports]; rfl
  · intro x g b z d nf size fits
    have call := eq.heapEntry reuse.normInto32.trapFree
    have zero : reuse.normInto32.bound = fun _ => 0 := by
      funext ⟨a, w, c, k, v, ⟨out⟩⟩
      exact reuse.normInto32.bound_eq a w c k v out
    simp only [zero, Nat.add_zero, eq.within] at call
    have width : (Demos.Gpt32.layerNorm32 x g b d nf).size = d.toNat :=
      LeanExe.Dialect.build_size d _
    exact session (v := nf) file call rfl
      (fun dst h => normInto_eq x g b d nf dst (h.trans width)) (size.trans width.symm) fits
  · intro x w b z k n size fits
    have call := eq.heapEntry reuse.linearInto32.trapFree
    have zero : reuse.linearInto32.bound = fun _ => 0 := by
      funext ⟨a, u, c, i, j, ⟨out⟩⟩
      exact reuse.linearInto32.bound_eq a u c i j out
    simp only [zero, Nat.add_zero, eq.within] at call
    have width : (Demos.Gpt32.linear32 x w b k n).size = n.toNat :=
      LeanExe.Dialect.build_size n _
    exact session (v := n) file call rfl
      (fun dst h => linearInto_eq x w b k n dst (h.trans width)) (size.trans width.symm) fits

#print axioms checked

end Performance.Numerical.Resident
