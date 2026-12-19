module

public import DirectX86.SlotLower
public import DirectX86.ObjectFile

/-! Check a list of candidate sites against the executable. A row packs a
32-bit code offset followed by a 32-bit stack displacement whose low three
bits identify the operation. Rows need not cover all of the text. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link _root_.X86.Demo

structure Site where
  off : Nat
  pos : Nat
  op : BinOp

def site (rows : Disk) (i : Nat) : Site :=
  let tag := rows.read (8*i + 4) 4
  let op := match tag % 8 with
    | 0 => BinOp.add
    | 1 => .sub
    | 2 => .mul
    | 3 => .and
    | 4 => .or
    | _ => .xor
  ⟨rows.read (8*i) 4, tag / 8, op⟩

def Site.len (s : Site) : Nat := (block s.op s.pos).length

def checkSite (e rows : Disk) (code size i : Nat) : Bool :=
  let s := site rows i
  let prev := site rows (i-1)
  (i == 0 || prev.off + prev.len ≤ s.off) && s.off + s.len ≤ size &&
    verified s.op s.pos &&
    e.agrees (code + s.off) s.len (block s.op s.pos).toByteArray

def checkSites (o e rows : Disk) (count : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some code =>
    rows.size == count * 8 && (List.range count).all (checkSite e rows code (o.length 1))

def Sites (o e rows : Disk) (count : Nat) : Prop :=
  rows.size = count * 8 ∧
  ∃ code, locate o e .code = some code ∧
    ∀ i, i < count →
      let s := site rows i
      let prev := site rows (i-1)
      (i = 0 ∨ prev.off + prev.len ≤ s.off) ∧ s.off + s.len ≤ o.length 1 ∧
        Implements s.op s.pos (e.bytes (code + s.off) s.len)

theorem sites {o e rows : Disk} {count : Nat} (ok : checkSites o e rows count = true) :
    Sites o e rows count := by
  unfold checkSites at ok
  split at ok
  next => contradiction
  next code found =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    refine ⟨ok.1, code, found, fun i lt => ?_⟩
    have hit := ok.2 i (List.mem_range.mpr lt)
    simp only [checkSite, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    obtain ⟨⟨⟨order, fits⟩, valid⟩, same⟩ := hit
    have eq := Disk.agrees_bytes same
    rw [List.toList_data_toByteArray] at eq
    exact ⟨order, fits, eq ▸ implements valid⟩

#print axioms sites

end LeanExe.X86.Slot
