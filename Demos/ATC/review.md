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
