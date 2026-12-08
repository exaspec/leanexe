module

public import TestSupport.Modules.Trajectory

@[expose] public section

/-! The cases of the module `trajectory`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Trajectory.Cases.lines
