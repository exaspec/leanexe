module

public import DirectX86.ChildReturn
public import DirectX86.CallBytesRun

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

def AtWords (ws : Words) (first : Nat) (vs : List Wasm.Value) : Prop :=
  ∀ i v, vs[i]? = some v → Represents (ws (first+i)).toBitVec v

theorem Window.words (win : Window size first count)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) ws v)
    (i : Nat) (lt : i < count) :
    word X v ((addr F.layout.bp first).toNat + 8*i) (ws (first+i)).toBitVec := by
  have := win.fits
  rw [win.address F,show F.layout.bp.toNat + 8*first + 8*i = F.layout.bp.toNat + 8*(first+i)
    by omega]
  exact cell_word cells (by omega)

theorem Window.vector (win : Window size first count)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) ws v)
    (held : AtWords ws first args) (limit : args.length ≤ count) :
    VectorAt X v (addr F.layout.bp first) args := by
  have := win.fits
  have := cells.room
  refine ⟨by rw [win.address F]; omega,?_⟩
  intro i val found
  have := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨_,held i val found,win.words cells i (by omega) _ (.inl rfl)⟩

theorem read_word {a b : U64} (held : word X v p a)
    (read : PointsTo v.kernel.space X.footprint v.mem .read p b.toBytes) : a = b := by
  apply word.unique held
  unfold word
  rw [← ((held _ (.inl rfl)).values.symm.trans read.values)]
  exact held

theorem Window.read (win : Window size first count)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) ws v)
    (present : VectorAt X v (addr F.layout.bp first) args) (limit : args.length ≤ count) :
    AtWords ws first args := by
  intro i val found
  have := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨u,rep,read⟩ := present.2 _ _ found
  rwa [read_word (win.words cells i (by omega)) read]

def Allocation.link (F : Allocation m im X s h x size debit stop) :=
  Bits.ofNat 64 (F.layout.bp.toNat-8)

theorem Allocation.link_pos (F : Allocation m im X s h x size debit stop) :
    F.link.toNat = F.layout.bp.toNat-8 := Nat.mod_eq_of_lt (by have : F.layout.bp.toNat < 2^64 := F.layout.bp.isLt; omega)

theorem Allocation.link_sp (F : Allocation m im X s h x size debit stop) :
    F.layout.bp = F.link+8 := by
  have := F.room
  have : F.layout.bp.toNat < 2^64 := F.layout.bp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  change F.layout.bp.toNat = (F.link.toNat+8)%2^64
  rw [F.link_pos]
  omega

theorem Backing.link (old : Backing F v) : ∃ val, word X v F.link.toNat val := by
  let i := (F.layout.bp.toNat - 8 - s.stackLow) / 8
  have := F.room
  have := F.layout.aligned
  have := F.placed.floor
  have := F.layout.base
  have := F.layout.top
  have pos : s.stackLow+8*i = F.link.toNat := by rw [F.link_pos]; dsimp [i]; omega
  rw [← pos]
  have := F.link_pos
  exact old.stack i (by omega)

#print axioms Window.read
#print axioms Backing.link

end LeanExe.X86.Execution
