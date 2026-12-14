# Two successful Option binds with an expensive intermediate function

When a lookup returns `some w` and a decoder at `w` returns `some i`, a step
reduces to its continuation at `i`. Direct simplification with both equations
can leave the kernel comparing terms that reduce the decoder at a symbolic
encoding. In [step_at](../../../LeanExe/RV32/Proof/Machine.lean) the tactics
finished quickly but the kernel exceeded 4 GiB under Lean 4.36.0.

Prove the two-bind equation over arbitrary input, decoder and continuation
first. Rewrite the input, use the definition of bind on `some`, and rewrite
the decoder application. Apply that lemma to the concrete functions and pass
the round-trip theorem as the second equation. Keeping both functions as
variables in the helper prevents reduction of their bodies in this check.
Compare the kernel time under the same profiler, and check the unchanged
public statement by kernel replay. The [general entry](../kernel-evaluation-costs/README.md)
covers other expensive comparisons.
