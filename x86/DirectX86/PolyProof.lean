module

public import DirectX86.Poly
public import DirectX86.Composition
public import DirectX86.Size

@[expose] public section

open X86 X86.User X86.Demo Wasm

namespace LeanExe.X86.Poly
open Verified.Examples.Poly

/-- Run the translator once with symbolic arguments. The equality is a check
of the actual function body in the module produced by verified_compile. -/
theorem lowered : lower compiled.module 2 3 =
    some (.sub (.add (.mul (.param 0) (.param 1)) (.mul (.param 2) (.param 2))) (.literal 7)) := by
  decide +kernel

/-- The instruction count is independent of the immediate values, even
though the encoder can use a shorter form for some of them. -/
theorem total (a b c : UInt64) : ∃ bytes, elf a b c = some bytes := by
  unfold elf
  refine ⟨_, emit_some (inputs a b c) lowered ?_⟩
  simp only [program, Term.close, Expr.code, List.length_append,
    List.length_cons, List.length_nil]
  decide +kernel

/-- For every argument triple for which we emit an ELF, Talos returns
the Lean word without altering the store. Every fair run of this ELF
under Rattle's Ready assumptions prints the word and exits with zero. -/
theorem correct (a b c : UInt64) {bytes : List Byte} (h : elf a b c = some bytes) :
    (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
      Wasm.run (fuel + 1) compiled.module 2 st [.i64 c, .i64 b, .i64 a] env =
        .Success [.i64 (poly a b c)] st) ∧
    PrintsWhenRun (File.ofList bytes) (output (poly a b c)) := by
  exact emit_of_pure (y := poly a b c) h fun env st => compiled.poly.pure env st (a, b, c)

#print axioms total
#print axioms correct

end LeanExe.X86.Poly
