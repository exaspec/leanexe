module

public import DirectX86.ChildPreserves

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

variable {first count next : Nat} {r d : Region} {z : Machine}
  {status : UInt32}

theorem Backing.slots (back : Backing F v) :
    ∃ ws, Cells X s.code (Interval.text im) F.layout.bp (size/8) ws v := by
  have al := F.placed.floor
  have := F.layout.aligned
  have := F.layout.base
  have := F.layout.top
  have := F.layout.bottom
  have := F.placed.top
  have holds : ∀ j, ∃ val, j < size/8 → word X v (F.layout.bp.toNat+8*j) val := by
    intro j
    by_cases good : j < size/8
    · let i := (F.layout.bp.toNat - s.stackLow) / 8 + j
      have addr : s.stackLow + 8*i = F.layout.bp.toNat + 8*j := by dsimp [i]; omega
      obtain ⟨val,held⟩ := back.stack i (by omega)
      exact ⟨val,fun _ => addr ▸ held⟩
    · exact ⟨0,fun lt => (good lt).elim⟩
  obtain ⟨words,ok⟩ := Classical.axiomOfChoice holds
  refine ⟨fun i => UInt64.ofBitVec (words i),back.apart,?_,F.layout.aligned,by omega,back.code,?_⟩
  · rw [Interval.text_size]
    exact Nat.le_trans F.placed.before_stack F.layout.bottom
  · intro i lt
    rw [(show Window size i 0 from ⟨lt,by omega⟩).address F]
    exact ok i lt

theorem cell_word {start : Nat} {code : List Byte} {sp : U64}
    (cells : Cells X start code sp n ws v) (lt : i < n) :
    word X v (sp.toNat+8*i) (ws i).toBitVec := by
  rw [← cells.address lt]
  exact cells.data _ lt

structure Paused (F : Allocation m im X s h x size debit stop)
    (first count : Nat) (ws : Words) (y : Machine) : Prop where
  window : Window size first count
  backing : Backing F y.v
  cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) ws y.v
  instanceReg : y.a.gpr.get .r12 = s.instancePtr.base
  vectorReg : y.a.gpr.get .r13 = s.vector
  retained : Retains x.a y.a

theorem Paused.same (r : Paused F first count ws y)
    (keep : Kept m X (F.child first count next) h y.v z.v)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) us z.v)
    (lt : i < first) : us i = ws i := by
  have := F.layout.bottom
  have bound := Nat.lt_trans lt r.window.index
  apply UInt64.toBitVec_inj.mp
  apply word.unique (cell_word cells bound)
  refine (r.window.nested F next).parent F.placed F.clean keep
    (.inl (F.layout.word_inside bound)) ?_ ?_ (cell_word r.cells bound)
  · simp only [Region.apart,Site.stack,Allocation.child]
    omega
  · simp only [Region.apart,Site.args,Allocation.child,r.window.address F]
    omega

theorem Paused.resume (r : Paused F first count ws y)
    (back : Returned m im X (F.child first count next) h y t status vs z)
    (ok : h.admits t.host) :
    ∃ us, InFrame F t us next z ∧ ∀ i, i < first → us i = ws i := by
  have restored := r.window.recover back r.backing
  obtain ⟨us,cells⟩ := restored.slots
  exact ⟨us,⟨⟨restored,back.memory,back.world,ok,cells,BitVec.eq_of_toNat_eq back.rsp,
    back.instanceSave.trans r.instanceReg,back.vectorSave.trans r.vectorReg,
    r.retained.trans back.retained,back.direction,back.rounding⟩,back.rip⟩,
    fun _ => r.same back.caller cells⟩

#print axioms Paused.resume

end LeanExe.X86.Execution
