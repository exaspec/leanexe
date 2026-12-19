module

public import DirectX86.RefPath

/-! Semantics of the corresponding Wasm path, including the same
write, child, count and new pending head as in the native calculation. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Slot

def fetchHeader (d : UInt64) : Wasm.Program :=
  [.localGet 10, .constI64 d, .subI64, .wrapI64, .load64 0]

def requireHeader (v : UInt64) : Wasm.Program :=
  [.constI64 v, .neI64, .iff 0 0 [.unreachable] []]

def linkChild : Wasm.Program :=
  [.localGet 10, .constI64 40, .subI64, .wrapI64, .localGet 2, .store64 0,
    .localGet 10, .localSet 2]

def release : Wasm.Program :=
  fetchHeader 48 ++ (requireHeader refMagic ++ (fetchHeader 40 ++
    (.localSet 1 :: .localGet 1 :: (requireHeader 1 ++ linkChild))))

variable {α : Type} {s : Snapshot α} {m : Wasm.Module}

theorem fetch_source (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (ps ls : List Wasm.Value) (rest : Wasm.Program)
    (x d val : UInt64) (get : (Wasm.Locals.mk ps ls []).get 10 = some (.i64 x))
    (safe : (low32 (x-d)).toNat + 8 ≤ st.mem.pages * 65536)
    (eq : st.mem.read64 (low32 (x-d) + 0) = val) :
    Wasm.exec (fuel+1) m st ⟨ps,ls,[]⟩ (fetchHeader d ++ rest) env =
      Wasm.exec (fuel+1) m st ⟨ps,ls,[.i64 val]⟩ rest env := by
  have valid : ¬ (low32 (x-d)).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536 :=
    Nat.not_lt.mpr safe
  unfold low32 at valid eq
  simp only [fetchHeader, List.cons_append, List.nil_append, Wasm.exec, Wasm.execOne.eq_def,
    get, valid, ↓reduceIte, eq]

theorem require_source (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (ps ls : List Wasm.Value) (rest : Wasm.Program) (val : UInt64) :
    Wasm.exec (fuel+1) m st ⟨ps,ls,[.i64 val]⟩ (requireHeader val ++ rest) env =
      Wasm.exec (fuel+1) m st ⟨ps,ls,[]⟩ rest env := by
  simp only [requireHeader, List.cons_append, List.nil_append, Wasm.exec, Wasm.execOne.eq_def,
    ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

theorem link_source (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (ps ls : List Wasm.Value) (x y : UInt64)
    (params : ps.length = 1) (locals : ls.length = 12)
    (child : ls[9]? = some (.i64 x)) (head : ls[1]? = some (.i64 y))
    (safe : (low32 (x-40)).toNat + 8 ≤ st.mem.pages * 65536) :
    Wasm.exec (fuel+1) m st ⟨ps,ls,[]⟩ linkChild env =
      .Fallthrough {st with mem := st.mem.write64 (low32 (x-40) + 0) y}
        ⟨ps,ls.set 1 (.i64 x),[]⟩ := by
  have valid : ¬ (low32 (x-40)).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536 :=
    Nat.not_lt.mpr safe
  unfold low32 at valid ⊢
  have get : (Wasm.Locals.mk ps ls []).get 10 = some (.i64 x) := by
    simpa [params, locals] using child
  have get2 : ∀ vs, (Wasm.Locals.mk ps ls vs).get 2 = some (.i64 y) := by
    intro vs
    simpa [params, locals] using head
  have put2 : (Wasm.Locals.mk ps ls [.i64 x]).set? 2 (.i64 x) =
      some ⟨ps,ls.set 1 (.i64 x),[.i64 x]⟩ := by simp [params, locals]
  simp only [linkChild, Wasm.exec, Wasm.execOne.eq_def, get, get2, put2, valid, ↓reduceIte]

#print axioms fetch_source
#print axioms require_source
#print axioms link_source

end LeanExe.X86.Loop
