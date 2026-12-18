module

public import DirectX86.Runtime
public import X86Demo.Proofs.Correct

@[expose] public section

open X86 X86.Demo

namespace LeanExe.X86.Runtime

variable {n : Nat}

theorem encodes_code (t : Tree n) : t.code.all encodes = true := by
  induction t with
  | arg i =>
    unfold Tree.code reg
    split <;> decide +kernel
  | const x => simp [Tree.code, encodes_movImm]
  | un op | bin op =>
    simp only [Tree.code, List.all_append, *]
    cases op <;> decide +kernel
  | selectNegative =>
    simp only [Tree.code, List.all_append, *]
    decide +kernel

theorem encodes_function (t : Tree n) : (t.code ++ [ret]).all encodes = true := by
  simp only [List.all_append, encodes_code]
  decide +kernel

theorem functionBytes_eq (t : Tree n) : functionBytes t = assemble t.code ++ [0xc3] := by
  unfold functionBytes
  rw [assemble_append]
  exact congrArg (assemble t.code ++ ·) (by decide +kernel)

#print axioms encodes_function
#print axioms functionBytes_eq

end LeanExe.X86.Runtime
