module

public import DirectX86.SourcePages

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {make : UInt32 → Wasm.Instruction} {ty : ValueType}

theorem Checks.load (kind : Encoding.Spec.Validity.Load make ty) (off : UInt32)
    (allowed : Native.scalarInstruction (make off) = true) :
    Checks e (n+1) f (make off) [.i32] [ty] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨addr,eq,ta⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨x,rfl⟩ := type_i32 ta
  cases kind with
  | v128 | v128_64_splat => simp [Native.scalarInstruction] at allowed
  | i32_8 =>
    simp only [execOne.eq_def]
    split
    next bad => exact .trap .outOfBoundsMemory (.single (.load8UTrap bad))
    next good =>
      have fits := Nat.le_of_not_gt good
      exact .fall ok loc (Stack.push trivial)
        (.single (.load8U fits))
  | i32 =>
    simp only [execOne.eq_def]
    split
    next bad => exact .trap .outOfBoundsMemory (.single (.load32Trap bad))
    next good =>
      have fits := Nat.le_of_not_gt good
      exact .fall ok loc (Stack.push trivial)
        (.single (.load32 fits))
  | i64 =>
    simp only [execOne.eq_def]
    split
    next bad => exact .trap .outOfBoundsMemory (.single (.load64Trap rfl bad))
    next good =>
      have fits := Nat.le_of_not_gt good
      exact .fall ok loc (Stack.push trivial)
        (.single (.load64 rfl fits))

theorem Checks.store (kind : Encoding.Spec.Validity.Store make ty) (off : UInt32)
    (allowed : Native.scalarInstruction (make off) = true) :
    Checks e (n+1) f (make off) [.i32,ty] [] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨value,addr,eq,ty,ta⟩ := args.pair
  change vs = _ at eq
  subst vs
  obtain ⟨x,rfl⟩ := type_i32 ta
  cases kind with
  | v128 => simp [Native.scalarInstruction] at allowed
  | i32_8 =>
    obtain ⟨y,rfl⟩ := type_i32 ty
    simp only [execOne.eq_def]
    split
    next bad => exact .trap .outOfBoundsMemory (.single (.store8Trap bad))
    next good =>
      have fits := Nat.le_of_not_gt good
      exact .fall (ok.write8 y.toUInt8 fits) loc Stack.empty
        (.single (.store8 fits))
  | i32 =>
    obtain ⟨y,rfl⟩ := type_i32 ty
    simp only [execOne.eq_def]
    split
    next bad => exact .trap .outOfBoundsMemory (.single (.store32Trap bad))
    next good =>
      have fits := Nat.le_of_not_gt good
      exact .fall (ok.write32 y fits) loc Stack.empty
        (.single (.store32 fits))
  | i64 =>
    obtain ⟨y,rfl⟩ := type_i64 ty
    simp only [execOne.eq_def]
    split
    next bad => exact .trap .outOfBoundsMemory (.single (.store64Trap rfl bad))
    next good =>
      have fits := Nat.le_of_not_gt good
      exact .fall (ok.write64 y fits) loc Stack.empty
        (.single (.store64 rfl fits))

#print axioms Checks.load
#print axioms Checks.store

end LeanExe.X86.Execution.Fuel
