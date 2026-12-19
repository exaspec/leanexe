module

public import DirectX86.Stage

/-! Lift a straight-line proof to a composable stage, including
the local updates and the surrounding native code. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native
open LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Slot

variable {α : Type}

def boundary (st : Wasm.Store α) (ls : Wasm.Locals)
    (holds : IntRegs → MachineView → Prop) : Relation α :=
  fun t us r v => t = st ∧ us = ls ∧ holds r v

theorem path_of_reaches {X : Setting} {P : IntRegs → MachineView → Prop}
    {n : Nat} {r v} (run : Reaches X P n r v) : Path X P r v := by
  cases n with
  | zero => exact .done run
  | succ => exact .more run fun _ _ post => .done post

theorem Stage.flow {c : Slot.Context} {a d : Point} {ps ls : List Wasm.Value}
    {p : Wasm.Program} {bytes : List UInt8} {peak steps : Nat}
    (h : Flow c a d ps ls p bytes peak steps) (base : c.base = a.types.length)
    (stack : d.types = a.types) (depth : Nat) (labels : List Target) (b : Builder)
    (st : Wasm.Store α) (env : Wasm.HostEnv α) (fuel : Nat) (X : Setting)
    (addr : Nat) (sp : U64) (pre post : List Byte) (r : IntRegs) (v : MachineView) :
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    Stage ⟨c.m, c.f, depth, labels, a.types, env, fuel+1, X⟩ p b (extend b bytes peak)
      (boundary st (a.source c) fun u w => u = r ∧ w = v ∧ At X addr code sp c.n a.words pre.length u w)
      (boundary st (d.source (c.update ps ls)) fun u w =>
        At X addr code sp c.n d.words (pre.length+bytes.length) u w ∧
        Keeps r u ∧ Outside X sp c.n v w) := by
  intro code
  constructor
  · have eq := h.lower base depth labels b
    rw [stack] at eq
    exact eq
  rintro st2 ls2 u2 w2 ⟨e1, e2, e3, e4, init⟩
  subst st2 ls2 u2 w2
  refine path_of_reaches ((h.native X addr sp r v pre post init).mono ?_)
  intro u w fin
  exact ⟨st, d.source (c.update ps ls), ⟨rfl, rfl, fin⟩, h.wasm fuel st env⟩

#print axioms path_of_reaches
#print axioms Stage.flow

end LeanExe.X86.Native
