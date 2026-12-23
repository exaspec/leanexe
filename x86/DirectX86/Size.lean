module

public import DirectX86.Emit
public import X86.Proofs.Encode.RoundTrip

@[expose] public section

/-! A sufficient size test that does not depend on immediate values.
Rattle checks the architectural limit when accepting each encoding. -/

open X86 X86.Demo X86.Encode X86.Decode

namespace LeanExe.X86

theorem encoded_length {d : Dialect} {i : Instr} {bs : List Byte}
    (h : encodePortably d i = some bs) : bs.length ≤ 15 := by
  have mem : bs ∈ portableEncodings d i := best_mem h
  obtain ⟨_, _, hf⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, hb⟩ := List.mem_filterMap.mp hf
  have bytes := (Option.filter_eq_some_iff.mp hb).1
  obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp bytes
  dsimp only at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  exact leb_iff.mp (Bool.and_eq_true_iff.mp ok).2

theorem assemble_length (code : Code) :
    (assemble code).length ≤ 15 * code.length := by
  induction code with
  | nil => simp [assemble]
  | cons i code ih =>
    unfold assemble at *
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm _ 15]
    apply Nat.add_le_add _ ih
    cases h : encodePortably (baseline .long64 []) i with
    | none => exact Nat.zero_le _
    | some bs => exact encoded_length h

theorem fits_of_instructions (e : Expr)
    (h : fits (headerSize + 15 * (program e).length)) : fits (executable e).length := by
  have size : (executable e).length = headerSize + (assemble (program e)).length :=
    List.length_append
  rw [size]
  have bound := assemble_length (program e)
  simp only [fits, stackSize, pageBytes] at h ⊢
  omega

/-- Check the instruction count once for a term with symbolic arguments. -/
theorem emit_some {n : Nat} {m : Wasm.Module} {index : Nat} {t : Term n}
    (args : Fin n → UInt64) (ht : lower m index n = some t)
    (h : fits (headerSize + 15 * (program (t.close args)).length)) :
    emit m index args = some (executable (t.close args)) := by
  simp only [emit, ht, ite_eq_left (fits_of_instructions _ h)]

#print axioms emit_some

end LeanExe.X86
