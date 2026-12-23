module

public import DirectX86.AuditedWindow

/-! Verify caller intervals in linked programs without evaluating the
entire module compiler inside the kernel. The candidate table is input
to the checker. No property of the scanner is assumed. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch

structure Candidate where
  off : Nat
  target : Nat
  slot : Nat

def candidate (rows : Disk) (i : Nat) : Candidate :=
  ⟨rows.read (12*i) 4, rows.read (12*i+4) 4, rows.read (12*i+8) 4⟩

def Candidate.bytes (c : Candidate) (e : Disk) (code : Nat) :=
  fileBytes (e.read (code+c.off) 24) 24

def checkRow (e rows : Disk) (code size : Nat) (entries : Array Nat) (i : Nat) : Bool :=
  let c := candidate rows i
  let stop := enclosingEnd entries size (c.off+11)
  let bytes := c.bytes e code
  let delta := Bits.ofNat 64 (stop-21-(c.off+24))
  (i == 0 || (candidate rows (i-1)).off + 24 ≤ c.off) &&
    c.off+24+21 ≤ stop && stop ≤ size && entries.contains c.target &&
    checkSite (bytes.take 16) c.off c.target c.slot &&
    statusOK (bytes.drop 16) delta

def checkRows (o e rows : Disk) (first count : Nat) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some code =>
    12*(first+count) ≤ rows.size &&
      (List.range count).all fun j => checkRow e rows code (o.length 1) entries (first+j)
  | _, _ => false

def CheckedRow (o e rows : Disk) (i : Nat) : Prop :=
  ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
    let c := candidate rows i
    let stop := enclosingEnd entries (o.length 1) (c.off+11)
    (i = 0 ∨ (candidate rows (i-1)).off + 24 ≤ c.off) ∧
    c.off+24+21 ≤ stop ∧ stop ≤ o.length 1 ∧ c.target ∈ entries ∧
    ∀ (X : Setting) (a : IntRegs) (v : MachineView) (base : Nat),
      a.rip = pc (base+c.off) 0 → base + o.length 1 < 2^47 →
      PointsTo v.kernel.space X.footprint v.mem .execute (base+c.off) (c.bytes e code) →
      ∃ delta, pc (base+c.off+16) 8 + delta = pc base (stop-21) ∧
        Window X a v (c.bytes e code) base c.off c.target c.slot delta

def Windows (o e rows : Disk) (first count : Nat) : Prop :=
  12*(first+count) ≤ rows.size ∧
    ∀ i, first ≤ i → i < first+count → CheckedRow o e rows i

theorem windows {o e rows : Disk} {first count : Nat}
    (h : checkRows o e rows first count = true) : Windows o e rows first count := by
  unfold checkRows at h
  split at h
  next entries code table loc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨h.1, fun i lo hi => ⟨entries, code, table, loc, ?_⟩⟩
    have ok := h.2 (i-first) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo] at ok
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, Array.contains_iff_mem] at ok
    obtain ⟨⟨⟨⟨⟨order, room⟩, fits⟩, entry⟩, setup⟩, branch⟩ := ok
    refine ⟨order, room, fits, entry, ?_⟩
    intro X a v base rip low held
    let c := candidate rows i
    let stop := enclosingEnd entries (o.length 1) (c.off+11)
    let delta := Bits.ofNat 64 (stop-21-(c.off+24))
    obtain ⟨dest, exitLow, bound⟩ := exitFacts room fits low
    exact ⟨delta, dest, setup, branch, by simp [Candidate.bytes, fileBytes],
      rip, bound, exitLow, held⟩
  next => contradiction

theorem Windows.append {o e rows : Disk} {first n m : Nat} (a : Windows o e rows first n)
    (b : Windows o e rows (first+n) m) : Windows o e rows first (n+m) := by
  refine ⟨by rw [← Nat.add_assoc]; exact b.1, fun i lo hi => ?_⟩
  by_cases lt : i < first+n
  · exact a.2 i lo lt
  · exact b.2 i (by omega) (by omega)

#print axioms windows
#print axioms Windows.append

end LeanExe.X86.Link
