module

public import DirectX86.AcrossLoad
public import DirectX86.RecordLoad

/-! Nine Wasm instructions, a single branch fixup, and the corresponding
33 fetched instructions on the safe path. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Native LeanExe.X86.Link LeanExe.X86.Bounds

def readProgram : Wasm.Program :=
  (addressProgram ++ [.wrapI64]) ++ .load64 0 :: reuseProgram

def loadIndex (ws : Words) := low32 (ws 3 + ws 9 * 8)

def loaded (ws : Words) (word : UInt64) := put (address32 ws).words 13 word

def ReadStep (m : Wasm.Module) (f : Frame) (ps ls : List Wasm.Value) (n : Nat) (ws : Words)
    (one two three : List UInt8) : Prop :=
  (∀ depth targets b,
    (Native.sequence m f (depth+1) targets [] readProgram).run b =
      .ok (some [.i64], extend (reserveLoad (extend b one 16) f 13 0) three 14)) ∧
  ∀ {α : Type} (st : Wasm.Store α) (env : Wasm.HostEnv α) (fuel : Nat) (rest : Wasm.Program),
    let a := loadIndex ws
    let x := st.mem.read64 (a+0)
    st.mem.pages ≤ 65536 →
    a.toNat + 8 ≤ st.mem.pages * 65536 →
    Wasm.exec (fuel+1) m st ⟨ps, ls, []⟩ (readProgram ++ rest) env =
      Wasm.exec (fuel+1) m st ⟨ps, ls.set 9 (.i64 x), [.i64 x]⟩ rest env ∧
    Reads n ws (reloaded (loaded ws x)).words (one ++ two ++ three) 33
      (sum a 0) st.mem.pages x (163+childDelta)

theorem read_step {m : Wasm.Module} {f : Frame} {ps ls : List Wasm.Value} {n : Nat} {ws : Words}
    {one two three fault : List UInt8}
    (left : Segment ⟨m,f,0,n,ps,ls⟩ (initialPoint ws) (address32 ws)
      (addressProgram ++ [.wrapI64]) one 16 17)
    (right : ∀ us, Flow ⟨m,f,0,n,ps,ls⟩ ((initialPoint us).top 13) (reloaded us) ps
      (ls.set 9 (.i64 (us 13))) reuseProgram three 14 4)
    (emit : ∀ b, (plain m f 0 [.i32] (.load64 0)).run b =
      .ok ([.i64], reserveLoad b f 13 0))
    (run : Bounds.Runs two fault 13 0 childDelta)
    (len : one.length = 123) (width : two.length = 55) (room : 16 ≤ n) :
    ReadStep m f ps ls n ws one two three := by
  constructor
  · intro depth targets b
    have simple : ∀ i ∈ readProgram, straight i = true := by
      simp [readProgram, addressProgram, reuseProgram, straight]
    rw [sequence_plain _ _ _ _ _ _ simple]
    have first := left.compile b (.load64 0 :: reuseProgram)
    have last := (right ws).compile (reserveLoad (extend b one 16) f 13 0) []
    rw [List.append_nil] at last
    exact first.trans ((plain_cons reuseProgram (emit _)).trans last)
  intro α st env fuel rest a x fits safe
  have valid : a.toNat + (0 : UInt32).toNat + 8 ≤ st.mem.pages * 65536 := safe
  constructor
  · have h := (run m fuel st env ⟨ps,ls,[]⟩ (reuseProgram ++ rest) a fits).1
    rw [ite_eq_right (show ¬ a.toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536
      from Nat.not_lt.mpr valid)] at h
    rw [readProgram, List.append_assoc, List.cons_append]
    exact (left.wasm fuel st env _).trans (h.trans ((right (loaded ws x)).wasm fuel st env rest))
  · have actual := across m st left.native run width (right (loaded ws x)).native
      (show 13 < n by omega) (address32_word ws) fits valid
    rw [len] at actual
    exact actual

#print axioms read_step

end LeanExe.X86.Slot
