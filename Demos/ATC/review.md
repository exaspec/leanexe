# Proof and review notes

## History refinement

The VKB entries on [operation streams](../../VKB/entries/operation-stream-refinement/README.md)
and [non-vacuous statements](../../VKB/entries/non-vacuous-statements/README.md)
suggested proving both directions of acceptance and separating replay from the
constant-size state. I used a witness anywhere in the history with an explicit
condition on the intervening events. This makes freshness auditable without
reference to the state machine. `fresh_cons` reduces each such query by one event.

The first simplification of the state transition looped when boolean negation and
symmetric equality rewrites were included. Simplifying constructors first and
letting `grind` handle the remaining propositional goals works with only the
pinned Lean toolchain and LeanExe.Base. `accept_ite` exposes the accepting branches
of nested decisions without relying on tactics outside those imports.

`authorize_iff` compares replay with the independent policy, including refusal on
a gap and refusal of the turn-only case. This is an equivalence over histories.
It does not justify treating an arbitrary supplied history as a legal run.

## Arbitrary input streams

The inductive argument uses a separate, noncomputable journal. It records an
action according to the history predicate while the executable calls the flag
checker. Splitting on the executable decision and using both directions of
`check_iff` avoids rewriting the decision procedure under a dependent conditional.
`run_sound` compares their results for every finite input list. The conflict
theorem inspects the actual flags. `completion_order` extracts an issue followed
by a clear observation from the historical witnesses. In particular, the
presence of both events in either order would have been too weak.

A clean episode with the designated passage and authorization is a symbolic
accepting witness for every valid plan. The layer cannot prove that a host will
supply that evidence or that an observed aircraft obeys an issued clearance.

## Passage evidence

The numerical proof needed a monotonicity step for the product of observation age
and speed before linear arithmetic could finish. The lower bound is sharp under
the independent bounds in the model. A constant-speed track attains it, so an
empty trajectory set cannot explain a successful certificate. The adapter proof
first pulls an observed fact back through the journal, then through the list of
readings. This excludes bypassing the calculation with a raw passage event.

## Wake timing

I checked the four clauses against an implementation organized by pattern
matching. Exhaustion of the two nine-constructor types establishes the result
for arbitrary candidate durations. The timing proof then quantifies over two
clock intervals. The latest admissible roll start and the earliest admissible
current time witness the necessity of the comparison. This also explains why
the start of a clearance or a nominal clock value would give a weaker test.

## Fixed-size checks

The [word budget entry](../../VKB/entries/word-cost-bounds/README.md) suggested
checking order before arithmetic. I used subtraction to compare the elapsed
time with the minimum so the maximum timestamp does not need an extra word.
The zero-duration fallback for an unsupported pair requires its own guard.
The positive flag and the exact reference agree including that case.
`UInt64.toNat_inj` handles the zero word directly. Asking arithmetic
automation to derive a word equality from the cast alone did not close it.

## Rechecking

On Lean 4.36.0 the build-time namespace audit covered 66 theorems, including
generated declarations. The 39 explicitly named theorems also passed individual
axiom reports. The default kernel and lean4lean accepted the export of the
principal results, containing 4,454 declarations. A fresh kernel replay of
Demos.ATC.Replay passed. The multi-module leanchecker invocation on the namespace
crashed here, while replaying the modules one by one succeeded. The bundled
lean4lean could not read the toolchain's module header directly. Reading the
export avoids both issues. The [demo guide](README.md) includes the commands.
