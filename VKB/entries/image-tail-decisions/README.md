# Isolating the last part of an image

Use this check when a changed final byte should fail a kernel decision and
the full program exceeds the host's memory. The two ESP32-C3 SRAM images
end in the same 240 bytes of trap stubs, division code and reset code.

Check the original first. Compare the final slice with the code that
`LeanExe.RV32.tailPartOk` passes to `LeanExe.RV32.sliceOk`, including the
same bias for `LeanExe.RV32.udivmod64`. Prove the equivalence under the
exact length equation from the full proof. Rewrite the lower bound on
the file size before substituting that equation. Simultaneous simplification
can replace the size before the bound applies.

The [suffix check](../../../tests/baremetal/Esp32Tail.lean) proves
`TestSupport.RV32.Esp32Tail.suffix_eq` and evaluates
`TestSupport.RV32.Esp32Tail.suffix_checked`. On existing images,
`make esp32-tail-negative` flips the final byte in a copy, recomputes the
checksum and requires rejection by this same predicate. The two diagnostics
observed on Lean 4.36 were a false proposition from the tactic and a failed
conversion of the reflexivity proof in the kernel. An unrelated error fails
the test. The full file theorem still needs the length and all earlier parts.
