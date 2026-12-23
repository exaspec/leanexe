module

public import DirectX86.GuardRun
public import DirectX86.RecordReadFile

/-! Match the two ends of a loop to their source and file locations.
The intervening slot body is a separate proof obligation. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Native LeanExe.X86.Link

def releaseSlots (m : Wasm.Module) : Option Wasm.Program := do
  let f ← m.funcs[1]?
  let .block _ _ [.loop _ _ outer _ _] _ _ ← f.body.getLast? | none
  let .iff _ _ children _ _ _ ← outer[21]? | none
  let .iff _ _ record _ _ _ ← children[15]? | none
  let .block 0 0 [.loop 0 0 slots [] []] [] [] ← record[2]? | none
  return slots

def releaseHeader (m : Wasm.Module) : Option Wasm.Program :=
  (releaseSlots m).map (·.take 4)

def checkEdges (o e : Disk) (start next : Nat) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some pos =>
    match entries[4]?, entries[5]? with
    | some lo, some hi =>
      let top := next-1190
      lo ≤ top && top+1190 == next && top+86 ≤ start && start+210 ≤ next &&
      next+82 < hi && e.agrees (pos+top) 86 headBytes.toByteArray &&
        e.agrees (pos+next+77) 5 backBytes.toByteArray
    | _, _ => false
  | _, _ => false

def Entry (m : Wasm.Module) (first : List UInt8) : Prop :=
  first = headBytes ∧
  (∀ f depth targets top exit b, f.locals = List.replicate 13 .i64 →
    (Native.sequence m f (depth+1) (⟨top,0,[]⟩ :: ⟨exit,0,[]⟩ :: targets) [] header).run b =
      .ok (some [], guarded (comparedCode b) 13 exit)) ∧
  Native.put32 (Native.put32 (inputs ++ cmpBytes 13 ++ jumpBytes 13 0 0).toByteArray 77 5)
    82 1186 = first.toByteArray ∧
  (∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α)
    (s : Wasm.Locals) (ws : Words) (rest : Wasm.Program),
    s.get 9 = some (.i64 (ws 9)) → s.get 6 = some (.i64 (ws 6)) →
    Wasm.exec (fuel+1) m st s (header ++ rest) env =
      if ge (ws 9) (ws 6) = 0 then Wasm.exec (fuel+1) m st s rest env else .Break 1 st s) ∧
  ∀ n ws, 15 ≤ n → Tests n ws first

def BackEdge (m : Wasm.Module) (f : Frame) (last : List UInt8) (ps ls : List Wasm.Value)
    (n : Nat) (ws : Words) : Prop :=
  (∀ depth targets label b,
    (Native.sequence m f (depth+1) (⟨label,0,[]⟩ :: targets) [] (advanceProgram ++ [.br 0])).run b =
      .ok (none, back (Slot.extend b (last.take 77) 15) label)) ∧
  Native.put32 [0xe9,0,0,0,0].toByteArray 1 (2^32 - 1272) = (last.drop 77).toByteArray ∧
  (∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α),
    Wasm.exec (fuel+1) m st ⟨ps, ls, []⟩ (advanceProgram ++ [.br 0]) env =
      .Break 0 st ⟨ps, ls.set 8 (.i64 (ws 9 + 1)), []⟩) ∧
  ReturnsTo n ws (advanced ws).words last 11 1190

theorem back_edge {m : Wasm.Module} {f : Frame} {ps ls : List Wasm.Value}
    {n : Nat} {ws : Words} {bytes : List UInt8}
    (h : Flow ⟨m,f,0,n,ps,ls⟩ (initialPoint ws) (advanced ws) ps (ls.set 8 (.i64 (ws 9+1)))
      advanceProgram bytes 15 10) (len : bytes.length = 77) :
    BackEdge m f (bytes ++ backBytes) ps ls n ws := by
  unfold BackEdge
  rw [← len, List.take_left, List.drop_left]
  exact ⟨h.back_edge rfl rfl, jump_patch, fun fuel st env => h.break_zero fuel st env,
    advance h.native len⟩

def RecordLoop (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  ChildRead src m o e start next ∧ releaseHeader m = some header ∧
  ∃ entries pos lo hi, o.entries = some entries ∧ locate o e .code = some pos ∧
    entries[4]? = some lo ∧ entries[5]? = some hi ∧
    let top := next-1190
    lo ≤ top ∧ top+1190 = next ∧ top+86 ≤ start ∧ start+210 ≤ next ∧ next+82 < hi ∧
    Entry m (e.bytes (pos+top) 86) ∧
    ∀ (f : Frame) (ps ls : List Wasm.Value) (n : Nat) (ws : Words),
      (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some f.locals →
      ps.length = 1 → ls.length = 12 → 15 ≤ n → ls[8]? = some (.i64 (ws 9)) →
      BackEdge m f (e.bytes (pos+next) 82) ps ls n ws

theorem edges {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (read : ChildRead src m o e start next) (source : releaseHeader m = some header)
    (ok : checkEdges o e start next = true) : RecordLoop src m o e start next := by
  obtain ⟨_, entries, pos, _, _, table, loc, _, _, _, _, _, updates⟩ := read.1.2.2.1
  simp only [checkEdges, table, loc] at ok
  split at ok
  next lo hi low high =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨before, gap⟩, body⟩, inside⟩, after⟩, head⟩, jump⟩ := ok
    have one := Disk.agrees_bytes head
    have two := Disk.agrees_bytes jump
    rw [List.toList_data_toByteArray] at one two
    refine ⟨read, source, entries, pos, lo, hi, table, loc, low, high, before, gap, body, inside, after,
      ?_, ?_⟩
    · rw [← one]
      exact ⟨rfl, lower m, patch, fun fuel st env => header_source m fuel st env,
        fun _ ws room => test_header ws room⟩
    · intro f ps ls n ws layout params locals room idx
      rw [e.split (pos+next) 77 5, ← two]
      exact back_edge ((updates f ps ls n ws layout params locals room).2 idx) (by simp [Disk.bytes])
  next => contradiction

#print axioms back_edge
#print axioms edges

end LeanExe.X86.Loop
