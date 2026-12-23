module

public import DirectX86.RefSource

/-! Both nested ifs return with the updated store and pending list.
The original continuation runs with an empty operand stack. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Slot

variable {α : Type} {s : Snapshot α} {m : Wasm.Module}

theorem count_source (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (ps ls : List Wasm.Value) (rest : Wasm.Program)
    (params : ps.length = 1) (locals : ls.length = 12) :
    Wasm.exec (fuel+1) m st ⟨ps,ls,[.i64 1]⟩ (.localSet 1 :: .localGet 1 :: rest) env =
      Wasm.exec (fuel+1) m st ⟨ps,ls.set 0 (.i64 1),[.i64 1]⟩ rest env := by
  have store : (Wasm.Locals.mk ps ls [.i64 1]).set? 1 (.i64 1) =
      some ⟨ps,ls.set 0 (.i64 1),[.i64 1]⟩ := by simp [params, locals]
  have get : (Wasm.Locals.mk ps (ls.set 0 (.i64 1)) []).get 1 = some (.i64 1) := by
    simp [params, locals]
  simp only [Wasm.exec, Wasm.execOne.eq_def, store, get]

theorem release_source (idx : Indexed s) (pending : s.ls[1]? = some (.i64 (s.ws 2)))
    (live : Live s) (m : Wasm.Module) (env : Wasm.HostEnv α) (fuel : Nat) :
    Wasm.exec (fuel+1) m s.st ⟨s.ps, s.ls.set 9 (.i64 s.child), []⟩ release env =
      .Fallthrough s.linked.st s.linked.frame := by
  let ls := s.ls.set 9 (.i64 s.child)
  have get : (Wasm.Locals.mk s.ps ls []).get 10 = some (.i64 s.child) := by
    simp [ls, idx.params, idx.locals]
  have len : ls.length = 12 := by simp [ls, idx.locals]
  rw [release, fetch_source _ _ _ _ _ _ _ _ _ _ get live.magicSafe live.tag, require_source,
    fetch_source _ _ _ _ _ _ _ _ _ _ get live.countSafe live.one, count_source _ _ _ _ _ _ _
      idx.params len, require_source]
  apply link_source m fuel s.st env s.ps (ls.set 0 (.i64 1)) s.child (s.ws 2) idx.params
    (by simp [len]) _ _ live.countSafe
  · simp [ls, idx.locals]
  · simpa [ls, List.getElem?_set] using pending

theorem live_source {n : Nat} {one two three : List UInt8}
    (idx : Indexed s) (pending : s.ls[1]? = some (.i64 (s.ws 2)))
    (mask : s.ls[6]? = some (.i64 (s.ws 7))) (setBit : bit (s.ws 7) (s.ws 9) ≠ 0)
    (live : Live s) (read : ReadStep m slotFrame s.ps s.ls n s.skip.ws one two three)
    (fits : s.st.mem.pages ≤ 65536)
    (safe : (loadIndex s.ws).toNat + 8 ≤ s.st.mem.pages * 65536)
    (env : Wasm.HostEnv α) (fuel : Nat) (rest : Wasm.Program) :
    Wasm.exec (fuel+3) m s.st s.frame (nullBody release ++ rest) env =
      Wasm.exec (fuel+3) m s.linked.st s.linked.frame rest env := by
  apply Indexed.marked s.linked idx env _ rest (fuel+2) mask setBit
  refine (read.2 s.st env (fuel+1) (nullTest release) fits safe).1.trans ?_
  change Wasm.exec (fuel+2) m s.st ⟨s.ps,s.ls.set 9 (.i64 s.child),[.i64 s.child]⟩
    (nullTest release) env = _
  simp only [nullTest, Wasm.exec, Wasm.execOne.eq_def]
  rw [ite_eq_left live.nonzero, ite_eq_left (show (1 : UInt32) ≠ 0 by decide),
    release_source idx pending live]
  rfl

theorem Indexed.linked (idx : Indexed s) : Indexed s.linked := by
  refine ⟨idx.params, by simp [Snapshot.linked, idx.locals], ?_, ?_⟩
  · have eq : s.linked.ws 9 = s.ws 9 := rfl
    rw [eq]
    simpa [Snapshot.linked, List.getElem?_set] using idx.index
  · have eq : s.linked.ws 6 = s.ws 6 := rfl
    rw [eq]
    simpa [Snapshot.linked, List.getElem?_set] using idx.width

#print axioms count_source
#print axioms release_source
#print axioms live_source
#print axioms Indexed.linked

end LeanExe.X86.Loop
