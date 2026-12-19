module

public import Demos.LearnedBias.Boundary
public import Demos.LearnedBias.OutputWeight

/-!
This module imports every module of the learned-bias example, and `Demos.lean` imports it.  The
kernel's evaluations are in `FifthBoundary`, `OutputBias`, `OutputOverflow`, and `OutputWeight`.
Each of those imports the one before it, so that no build runs two of the evaluations at once.
-/
