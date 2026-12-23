module

public import DirectX86.MappedBytes

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

def Region.contains (r : Region) (i : Nat) := r.base ≤ i ∧ i < r.base+r.size

def clear (allowed : Nat → Prop) (r : Region) : Prop :=
  ∀ i, r.contains i → ¬ allowed i

structure Writes (X : Setting) (allowed : Nat → Prop) (v w : MachineView) : Prop where
  kernel : w.kernel = v.kernel
  trace : w.trace = v.trace
  keep : ∀ {k : AccessKind} {a : Nat} {bytes : List Byte},
    PointsTo v.kernel.space X.footprint v.mem k a bytes → clear allowed ⟨a, bytes.length⟩ →
    PointsTo w.kernel.space X.footprint w.mem k a bytes

variable {X : Setting} {v w u : MachineView} {P Q : Nat → Prop} {p : Nat} {value : U64}

theorem Writes.refl : Writes X P v v := ⟨rfl, rfl, fun held _ => held⟩

theorem Writes.trans (left : Writes X P v w) (right : Writes X P w u) : Writes X P v u :=
  ⟨right.kernel.trans left.kernel, right.trace.trans left.trace,
    fun held sep => right.keep (left.keep held sep) sep⟩

theorem Writes.weaken (h : Writes X P v w) (sub : ∀ i, P i → Q i) : Writes X Q v w :=
  ⟨h.kernel, h.trace, fun held sep => h.keep held fun i mem hit => sep i mem (sub i hit)⟩

theorem Writes.of_outside {sp : U64} {n : Nat} (h : Outside X sp n v w)
    (sub : ∀ i, sp.toNat ≤ i → i < sp.toNat + 8*n → P i) : Writes X P v w := by
  refine ⟨h.kernel, h.trace, ?_⟩
  intro k a bs held sep
  constructor
  intro j b found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have miss := sep (a+j) ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩
  have single : PointsTo v.kernel.space X.footprint v.mem k (a+j) [b] := by
    obtain ⟨q, addr, val, perm⟩ := held.byte j b found
    exact .cons addr val perm .nil
  have outside : a+j+1 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ a+j := by
    by_cases before : a+j < sp.toNat
    · omega
    · have := mt (sub (a+j) (by omega)) miss
      omega
  exact (h.keep single outside).head

theorem Writes.word (h : Writes X P v w) (held : Execution.word X v p value)
    (sep : clear P ⟨p, 8⟩) : Execution.word X w p value :=
  fun k ok => h.keep (held k ok) sep

theorem Writes.cells {start n : Nat} {code : List Byte} {base : U64} {ws : Words}
    (h : Writes X P v w) (old : Cells X start code base n ws v)
    (text : clear P ⟨start, code.length⟩) (slots : clear P ⟨base.toNat, 8*n⟩) :
    Cells X start code base n ws w := by
  refine ⟨by rw [h.kernel]; exact old.apart, old.before, old.aligned, old.room,
    h.keep old.text text, ?_⟩
  intro i lt k access
  apply h.keep (old.data i lt k access)
  change clear P ⟨(addr base i).toNat, 8⟩
  rw [old.address lt]
  intro a inside
  apply slots
  simp only [Region.contains] at *
  omega

theorem Writes.world {α : Type} {h : Host α} {z : α} (change : Writes X P v w)
    (old : h.world z v) (stable : h.stable X) (sep : ∀ i, P i → ¬ h.privateByte i) :
    h.world z w := by
  refine stable z v w old change.kernel change.trace ?_
  intro k a bs held priv
  exact change.keep held fun i mem hit => sep i hit (priv i mem.1 mem.2)

#print axioms Writes.of_outside
#print axioms Writes.cells
#print axioms Writes.world

end LeanExe.X86.Execution
