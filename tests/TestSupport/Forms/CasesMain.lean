module

public import TestSupport.Modules.Forms

@[expose] public section

/-! The cases of the module `libforms`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Interval.AffineForms.Cases.lines
