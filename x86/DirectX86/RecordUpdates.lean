module

public import DirectX86.RecordLocal

/-! Specialize both local updates to the source loop and the respective
code intervals in the linked release function. The read from linear
memory between the address and the first interval is a separate step. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link

def releasePieces (m : Wasm.Module) : Option (Wasm.Program × Wasm.Program) := do
  let f ← m.funcs[1]?
  let .block _ _ [.loop _ _ outer _ _] _ _ ← f.body.getLast? | none
  let .iff _ _ children _ _ _ ← outer[21]? | none
  let .iff _ _ record _ _ _ ← children[15]? | none
  let .block _ _ [.loop _ _ slots _ _] _ _ ← record[2]? | none
  let .iff _ _ child _ _ _ ← slots[11]? | none
  return (child.take 9, slots.drop 12)

def updatesOK (o e : Disk) (first next : Nat) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some pos =>
    match entries[4]?, entries[5]? with
    | some lo, some hi =>
      lo ≤ first && first + 32 ≤ next && next + 77 ≤ hi &&
      e.agrees (pos+first) 32 reuseBytes.toByteArray &&
      e.agrees (pos+next) 77 advanceBytes.toByteArray
    | _, _ => false
  | _, _ => false

def LocalUpdates (m : Wasm.Module) (o e : Disk) (first next : Nat) : Prop :=
  releasePieces m = some (addressProgram ++ [.wrapI64, .load64 0] ++ reuseProgram,
    advanceProgram ++ [.br 0]) ∧
  ∃ entries pos lo hi, o.entries = some entries ∧ locate o e .code = some pos ∧
    entries[4]? = some lo ∧ entries[5]? = some hi ∧
    lo ≤ first ∧ first + 32 ≤ next ∧ next + 77 ≤ hi ∧
    ∀ (f : Native.Frame) (ps ls : List Wasm.Value) (n : Nat) (ws : Words),
      (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some f.locals →
      ps.length = 1 → ls.length = 12 → 15 ≤ n →
      let c : Context := ⟨m, f, 0, n, ps, ls⟩
      Flow c ((initialPoint ws).top 13) (reloaded ws) ps
          (ls.set 9 (.i64 (ws 13))) reuseProgram (e.bytes (pos+first) 32) 14 4 ∧
      (ls[8]? = some (.i64 (ws 9)) →
        Flow c (initialPoint ws) (advanced ws) ps (ls.set 8 (.i64 (ws 9+1)))
          advanceProgram (e.bytes (pos+next) 77) 15 10)

theorem ChildSegment.updates {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    {start first next : Nat} (seg : ChildSegment src m o e start)
    (pieces : releasePieces m = some (addressProgram ++ [.wrapI64, .load64 0] ++ reuseProgram,
      advanceProgram ++ [.br 0]))
    (ok : updatesOK o e first next = true) : LocalUpdates m o e first next := by
  obtain ⟨address, _⟩ := seg
  obtain ⟨pos, loc, _, shape, _⟩ := address.2
  obtain ⟨entries, _, found, _⟩ := address.1.1.layout
  simp only [updatesOK, found, loc] at ok
  split at ok
  next lo hi low high =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨before, apart⟩, after⟩, reload⟩, increment⟩ := ok
    have one := Disk.agrees_bytes reload
    have two := Disk.agrees_bytes increment
    rw [List.toList_data_toByteArray] at one two
    refine ⟨pieces, entries, pos, lo, hi, found, loc, low, high, before, apart, after, ?_⟩
    intro f ps ls n ws same params locals room c
    have fields : c.f.locals = List.replicate 13 .i64 := Option.some.inj (same.symm.trans shape)
    rw [← one, ← two]
    exact ⟨reuse_local c ws fields rfl params locals (show 14 ≤ n by omega),
      fun idx => advance_local c ws fields rfl params locals idx room⟩
  next => contradiction

#print axioms ChildSegment.updates

end LeanExe.X86.Slot
