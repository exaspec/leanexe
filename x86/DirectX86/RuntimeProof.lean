module

public import DirectX86.RuntimeFrame
public import DirectX86.SelectBody

@[expose] public section

open X86 X86.Demo X86.User

namespace LeanExe.X86.Runtime

variable {n : Nat} {X : Setting} {rest : Code} {initial g : Registers}
  {stack : List U64} {out : Traces} {args : Fin n → UInt64}

/-- The stack bound uses the same peak as registerBody.
A continuation that can use the computed word and the original stack
can be prefixed by the open expression's code. The code is independent
of the input values. This uses the stack and file layout of Rattle's Ends. -/
theorem body_at_peak (t : Tree n)
    (inputs : ∀ i, initial.get (reg i) = (args i).toBitVec)
    (kept : Kept initial g) (rsp : g.get .rsp = pointer stack)
    (room : stack.length + Native.peak t ≤ X.file.length)
    (k : ∀ g, Kept initial g → g.get .rsp = pointer stack →
        g.get .rax = (t.close args).eval.toBitVec → Ends X rest g stack out) :
    Ends X (t.code ++ rest) g stack out := by
  induction t generalizing rest g stack with
  | arg i =>
    exact .mov (k _ kept.rax rsp ((kept.input i).trans (inputs i)))
  | const x => exact .movImm (k _ kept.rax rsp rfl)
  | un op x ih =>
    simp only [Native.peak] at room
    simp only [Tree.code, List.append_assoc]
    exact ih kept rsp (by omega) fun g h sp a => .unary (k _ h.rax sp (by erw [a]; rfl))
  | bin op left right ihl ihr =>
    simp only [Native.peak] at room
    simp only [Tree.code, List.append_assoc]
    exact ihr kept rsp (by omega) fun g h sp b => .push b sp (by omega) <|
      ihl h.rsp rfl (by simp; omega) fun g h sp a => .pop sp <| .binary <|
        k _ h.rsp.rcx.rax rfl (by erw [a]; rfl)
  | selectNegative test yes no iht ihy ihn =>
    simp only [Native.peak] at room
    simp only [Tree.code, List.append_assoc]
    refine ihn kept rsp (by omega) fun _ h sp v => .push v sp (by omega) <|
      ihy h.rsp rfl (by simp; omega) fun _ h sp u => .push u sp (by simp; omega) <|
      iht h.rsp rfl (by simp; omega) fun g h sp t => .mov <| .pop sp <| .pop rfl <|
        .ifNegative (fun neg => .mov <| k _ h.r8.rsp.rcx.rsp.rax.rax rfl ?_)
          (fun pos => k _ h.r8.rsp.rcx.rsp.rax rfl ?_)
    · change (g.get .rax).msb = true at neg
      rw [t] at neg
      change (test.close args).eval.toBitVec.msb = true at neg
      rw [Tree.close, Expr.eval, neg]
      rfl
    · change (g.get .rax).msb = false at pos
      rw [t] at pos
      change (test.close args).eval.toBitVec.msb = false at pos
      rw [Tree.close, Expr.eval, pos]
      rfl

theorem peak_le (t : Tree n) : Native.peak t ≤ (assemble t.code).length := by
  have one : (assemble [push .rax]).length = 1 := by decide +kernel
  induction t <;> simp only [Native.peak, Tree.code, assemble_append, List.length_append] <;> omega

/-- The original byte-count bound follows from the live temporary bound.
A continuation that can use the computed word and the original stack
can be prefixed by the open expression's code. The code is independent
of the input values. This uses the stack and file layout of Rattle's Ends. -/
theorem body_correct (t : Tree n)
    (inputs : ∀ i, initial.get (reg i) = (args i).toBitVec)
    (kept : Kept initial g) (rsp : g.get .rsp = pointer stack)
    (room : stack.length + (assemble t.code).length ≤ X.file.length)
    (k : ∀ g, Kept initial g → g.get .rsp = pointer stack →
        g.get .rax = (t.close args).eval.toBitVec → Ends X rest g stack out) :
    Ends X (t.code ++ rest) g stack out := by
  exact body_at_peak t inputs kept rsp (Nat.le_trans (Nat.add_le_add_left (peak_le t) _) room) k

#print axioms body_at_peak
#print axioms body_correct

end LeanExe.X86.Runtime
