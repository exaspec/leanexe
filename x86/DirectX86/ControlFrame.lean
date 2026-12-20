module

public import DirectX86.ControlNested

/-! A machine call whose body can execute a data-dependent number of
instructions. The only writable region of this body is its slot array. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

def BodyPath (X : Setting) (start k n : Nat) (base : U64) (ws : Words)
    (body : List UInt8) (y : UInt64) (r : Nat := k) : Prop :=
  ∀ b w, At X (start+38) (window k body r) base n ws (15*k) b w →
    Path X (fun c u => ∃ us, us r = y ∧
      Control.Arrived X (start+38) (window k body r) base n us (15*k+body.length) b w c u) b w

theorem invokeAt {fn : Wasm.Function} {extra : Nat} {y : UInt64}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k r n m size charge : Nat}
    {sp base p q balance : U64} {caller args scratch : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore r)
    (checks : Checks k r) (params : k ≤ m) (space : 0 < m) (room : r < n)
    (slots : k ≤ r)
    (run : BodyPath X start k n base (placed scratch args k) body y r) :
    Path X (Success X a v (caller 2).toBitVec p q balance base sp m args y) a v := by
  refine invokeNestedPath h policy enough l checks params space room slots l.codeFrame
    (Nat.le_refl _) l.vectorStack ?_
  intro b w init _ funds _
  refine (run b w init).bind ?_
  rintro c u ⟨us, value, ⟨ip, top, cells⟩, kept, memory⟩
  exact .done ⟨us, value, ip, top, kept .r12 (by decide) (by decide),
    kept .r13 (by decide) (by decide), kept.retains,
    ⟨memory.kernel, memory.trace, fun held outside _ => memory.keep held outside⟩,
    memory.field funds l.fieldFrame.symm, _, _, cells⟩

theorem invokePath {fn : Wasm.Function} {extra : Nat} {y : UInt64}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge : Nat}
    {sp base p q balance : U64} {caller args scratch : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore)
    (checks : Checks k) (params : k ≤ m) (space : 0 < m) (room : k < n)
    (run : BodyPath X start k n base (placed scratch args k) body y) :
    Path X (Success X a v (caller 2).toBitVec p q balance base sp m args y) a v :=
  invokeAt h policy enough l checks params space room (Nat.le_refl _) run

#print axioms invokeAt
#print axioms invokePath

end LeanExe.X86.Copy
