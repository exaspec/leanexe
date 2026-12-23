module

public import DirectX86.RecordSlot
public import DirectX86.SlotPairFile

/-! Check the source path through the release function and the linked
105 bytes for the record child address calculation. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link

/-- Look inside the outer work-list loop, the nonempty mask branch,
the record branch, the slot loop and the branch for a set mask bit. -/
def sourceAddress (m : Wasm.Module) : Option Wasm.Program := do
  let f ← m.funcs[1]?
  let .block _ _ [.loop _ _ outer _ _] _ _ ← f.body.getLast? | none
  let .iff _ _ children _ _ _ ← outer[21]? | none
  let .iff _ _ record _ _ _ ← children[15]? | none
  let .block _ _ [.loop _ _ slots _ _] _ _ ← record[2]? | none
  let .iff _ _ child _ _ _ ← slots[11]? | none
  return child.take 5

def addressProgram : Wasm.Program :=
  [.localGet 3, .localGet 9, .constI64 8, .mulI64, .addI64]

def location (o e : Disk) (start : Nat) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some code =>
    match entries[4]?, entries[5]? with
    | some lo, some hi =>
      lo ≤ start && start + 105 ≤ hi &&
        e.agrees (code+start) 50 (inputs.map UInt8.ofBitVec).toByteArray
    | _, _ => false
  | _, _ => false

def Child (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start : Nat) : Prop :=
  Artifacts src m o e ∧ m.imports.length = 3 ∧ sourceAddress m = some addressProgram ∧
    ∃ entries code lo hi, o.entries = some entries ∧ entries[4]? = some lo ∧
      entries[5]? = some hi ∧ lo ≤ start ∧ start + 105 ≤ hi ∧ locate o e .code = some code ∧
      let one := (e.bytes (code+(start+50)) 28).map UInt8.toBitVec
      let two := (e.bytes (code+(start+50+28)) 27).map UInt8.toBitVec
      (e.bytes (code+start) 105).map UInt8.toBitVec = inputs ++ (one ++ two) ∧
      ChildStep one two ∧
      ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α)
        (l : Wasm.Locals) (ws : Words),
        l.get 3 = some (.i64 (ws 3)) → l.get 9 = some (.i64 (ws 9)) →
        Wasm.exec (fuel+1) m st l addressProgram env =
          .Fallthrough st {l with values := .i64 (ws 3 + ws 9 * 8) :: l.values}

theorem child {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start : Nat}
    (files : Artifacts src m o e) (imports : m.imports.length = 3)
    (source : sourceAddress m = some addressProgram)
    (arith : MultiplyAdd o e (start+50) 13) (loc : location o e start = true) : Child src m o e start := by
  obtain ⟨code, atCode, _, pair⟩ := arith
  obtain ⟨entries, _, table, _⟩ := files.layout
  simp only [location, table, atCode] at loc
  cases lower : entries[4]? with
  | none => simp [lower] at loc
  | some lo =>
    cases upper : entries[5]? with
    | none => simp [lower, upper] at loc
    | some hi =>
      simp only [lower, upper, Bool.and_eq_true, decide_eq_true_eq] at loc
      refine ⟨files, imports, source, entries, code, lo, hi, table, lower, upper,
        loc.1.1, loc.1.2, atCode, ?_,
        child_step (fun x y => (pair x y 8).1),
        fun fuel st env l ws obj slot => child_source fuel m st env l (ws 3) (ws 9) obj slot⟩
      have first := Disk.agrees_bytes loc.2
      rw [List.toList_data_toByteArray] at first
      rw [e.split (code+start) 50 55, e.split (code+start+50) 28 27,
        List.map_append, List.map_append, ← first]
      rfl

#print axioms child

end LeanExe.X86.Slot
