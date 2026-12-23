module

public import DirectX86.FrameData

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {z : Machine} {value : UInt64} {view : View} {first last : Builder}

open Bounds

def Free (g : Gpr) := g ≠ .rsp ∧ g ≠ .r12 ∧ g ≠ .r13 ∧ ¬Protected g

theorem Free.still {g : Gpr} (free : Free g) {reg : IntRegs} {u : U64} :
    Still reg (reg.set g u) := by
  intro k fixed
  have ne : k ≠ g := by
    rintro rfl
    rcases fixed with rfl | rfl | rfl | saved
    · exact free.1 rfl
    · exact free.2.1 rfl
    · exact free.2.2.1 rfl
    · exact free.2.2.2 saved
  simp [IntRegs.set,Table.get_set,ne]

theorem InFrame.loadWordAt {base dst : Gpr} {delta ptr val : U64} (r : InFrame F st ws p y)
    (enc : matchesOp (text im) p n (readData dst base delta) = true)
    (free : Free dst) (atPtr : y.a.gpr.get base + delta = ptr)
    (word : Readable X y.v ptr val) :
    Reaches X (fun a v => InFrame F st ws (p+n) ⟨a,v,y.f⟩ ∧
      a.gpr = y.a.gpr.set dst val) 1 y.a y.v := by
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ plain restart =>
    Bounds.read plain restart atPtr word.1 word.2.1 word.2.2 ?_
  rw [Reaches]
  exact ⟨r.next free.still rfl rfl,rfl⟩

theorem InFrame.storeWordAt {base src : Gpr} {delta ptr old : U64} (r : InFrame F st ws p y)
    (enc : matchesOp (text im) p n (storeAt base src delta) = true)
    (atPtr : y.a.gpr.get base + delta = ptr) (held : Writable X y.v ptr old)
    (inside : ∀ i, ptr.toNat ≤ i → i < ptr.toNat + 8 → s.inside m i)
    (same : t.host = st.host)
    (update : ∀ v, Writes X (Region.contains ⟨ptr.toNat,8⟩) y.v v →
      word X v ptr.toNat (y.a.gpr.get src) → Data m X s.instancePtr t v F.balance) :
    Reaches X (fun a v => InFrame F t ws (p+n) ⟨a,v,y.f⟩ ∧ a.gpr = y.a.gpr) 1 y.a y.v := by
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ plain restart =>
    storeAt_run plain restart atPtr held.1.1 held.1.2.1 held.2 ?_
  obtain ⟨now,localMem⟩ := write_word held cells.apart (y.a.gpr.get src)
  have writes : Writes X (Region.contains ⟨ptr.toNat,8⟩) y.v
      (writeAt y.v ptr (y.a.gpr.get src)) :=
    Writes.of_outside localMem (fun _ lo hi => ⟨lo,hi⟩)
  have mapped : word X (writeAt y.v ptr (y.a.gpr.get src)) ptr.toNat (y.a.gpr.get src) := by
    rintro _ (rfl | rfl)
    · exact now.1.2.2
    · exact now.2
  rw [Reaches]
  exact ⟨r.change writes (fun i h => inside i h.1 h.2) (update _ writes mapped) same,rfl⟩

#print axioms InFrame.loadWordAt
#print axioms InFrame.storeWordAt

end LeanExe.X86.Execution
