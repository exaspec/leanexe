module

public import TestSupport.KuramotoSivashinsky.Cases

@[expose] public section

/-! The cases of the module `ks`, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.KuramotoSivashinsky.Cases.lines
