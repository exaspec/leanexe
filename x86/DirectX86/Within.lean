module

public import DirectX86.CallSemantics

@[expose] public section

namespace LeanExe.X86.Execution

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {a b : Source α}
    {xs : List (Request α)} {k n : Nat}

def Within (m : Wasm.Module) (im : Native.Image) (k : Nat) (a : Source α) :=
  ∀ n xs b, Prefix m im n a xs b → b.charges.sum ≤ k

theorem Within.take (h : Within m im k a) (path : Prefix m im n a xs b) :
    Prefix m im k a xs b := by
  induction path with
  | nil fits => exact .nil (h n _ _ (.nil fits))
  | cons fits move _ ih =>
    exact .cons (h n _ _ (.nil fits)) move (ih fun t ys c rest =>
      h (max t n) _ _ (.cons (Nat.le_trans fits (Nat.le_max_right ..)) move
        (rest.weaken (Nat.le_max_left ..))))

#print axioms Within.take

end LeanExe.X86.Execution
