module

public import DirectX86.SlotLower
public import DirectX86.ObjectFile

/-! Check a list of candidate sites against the executable. Many sites
share a stack displacement and operation. Validate their common code
once, then check the bytes, bounds and ordering of every occurrence.
Neither the pattern table nor the list of sites is trusted. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link _root_.X86.Demo

structure Pattern where
  pos : Nat
  op : BinOp

/-- A 32-byte record starts with the byte displacement. Its three low
bits select the operation. The rest holds the proposed machine code. -/
def patternAt (table : Disk) (i : Nat) : Pattern :=
  let tag := table.read (32*i) 4
  let op := match tag % 8 with
    | 0 => BinOp.add
    | 1 => .sub
    | 2 => .mul
    | 3 => .and
    | 4 => .or
    | _ => .xor
  ⟨tag / 8, op⟩

def Pattern.len (p : Pattern) : Nat :=
  match p.op with
  | .mul => 28
  | _ => 27

def checkPattern (table : Disk) (i : Nat) : Bool :=
  let p := patternAt table i
  verified p.op p.pos &&
    table.agrees (32*i+4) p.len (block p.op p.pos).toByteArray

def Patterns (table : Disk) (start n : Nat) : Prop :=
  ∀ i, start ≤ i → i < start + n → checkPattern table i = true

theorem patterns {table : Disk} {start n : Nat}
    (ok : (List.range' start n).all (checkPattern table) = true) : Patterns table start n :=
  fun _ ge lt => List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨ge, lt⟩)

theorem Patterns.append {table : Disk} {start n m : Nat}
    (a : Patterns table start n) (b : Patterns table (start+n) m) :
    Patterns table start (n+m) := by
  intro i ge lt
  by_cases h : i < start+n
  · exact a i ge h
  · exact b i (by omega) (by omega)

/-- Each row gives the interval's code offset and index in the table. -/
def offset (rows : Disk) (i : Nat) : Nat := rows.read (8*i) 4
def index (rows : Disk) (i : Nat) : Nat := rows.read (8*i+4) 4

def checkSite (e table rows : Disk) (code size i : Nat) : Bool :=
  let key := index rows i
  let p := patternAt table key
  let off := offset rows i
  let prev := patternAt table (index rows (i-1))
  key < table.size / 32 && (i == 0 || offset rows (i-1) + prev.len ≤ off) &&
    off + p.len ≤ size &&
    e.read (code + off) p.len == table.read (32*key+4) p.len

def checkSites (o e table rows : Disk) (count : Nat) : Bool :=
  match locate o e .code with
  | none => false
  | some code =>
    rows.size == count * 8 && (List.range count).all (checkSite e table rows code (o.length 1))

def Sites (o e table rows : Disk) (count : Nat) : Prop :=
  rows.size = count * 8 ∧
  ∃ code, locate o e .code = some code ∧
    ∀ i, i < count →
      let p := patternAt table (index rows i)
      let off := offset rows i
      let prev := patternAt table (index rows (i-1))
      (i = 0 ∨ offset rows (i-1) + prev.len ≤ off) ∧ off + p.len ≤ o.length 1 ∧
        Implements p.op p.pos (e.bytes (code + off) p.len)

theorem sites {o e table rows : Disk} {count : Nat} (patternsOK : Patterns table 0 (table.size / 32))
    (ok : checkSites o e table rows count = true) : Sites o e table rows count := by
  unfold checkSites at ok
  split at ok
  next => contradiction
  next code found =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    refine ⟨ok.1, code, found, fun i lt => ?_⟩
    have hit := ok.2 i (List.mem_range.mpr lt)
    simp only [checkSite, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    obtain ⟨⟨⟨inside, order⟩, fits⟩, same⟩ := hit
    have template := patternsOK (index rows i) (Nat.zero_le _) (by simpa using inside)
    simp only [checkPattern, Bool.and_eq_true] at template
    obtain ⟨valid, agrees⟩ := template
    let p := patternAt table (index rows i)
    have matched : e.agrees (code + offset rows i) p.len (block p.op p.pos).toByteArray = true := by
      unfold Disk.agrees
      rw [same]
      exact agrees
    have eq := Disk.agrees_bytes matched
    rw [List.toList_data_toByteArray] at eq
    exact ⟨order, fits, eq ▸ implements valid⟩

#print axioms sites

end LeanExe.X86.Slot
