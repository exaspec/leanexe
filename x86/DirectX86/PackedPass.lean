module

public import DirectX86.FunctionPass
public import DirectX86.PackedLink

@[expose] public section

namespace LeanExe.X86.Native.Packed

abbrev Snapshot := Nat × Nat × Nat × List (Option Nat) × List (Nat × Label)

def snapshot (b : State) : Snapshot :=
  (b.code.size, b.code.value, b.slots, b.labels.toList, b.links.toList)

def resume (s : Snapshot) : State :=
  let (size, value, slots, labels, links) := s
  ⟨⟨size, value⟩, labels.toArray, links.toArray, slots⟩

theorem resume_snapshot (b : State) : resume (snapshot b) = b := rfl

def first (m : Wasm.Module) : Builder :=
  { labels := Array.replicate (m.imports.length + m.funcs.length) none }

def through (m : Wasm.Module) (i : Nat) : Option Snapshot :=
  ((earlier m 4096 i).run (first m)).toOption.map fun b => snapshot (pack b.2)

def advance (m : Wasm.Module) (i : Nat) (s : Snapshot) : Option Snapshot := do
  let fn ← m.funcs[i]?
  let (_, b) ← ((compileFunction m (m.imports.length+i) fn 4096).run (resume s)).toOption
  return snapshot b

private theorem reaches {m : Wasm.Module} {i : Nat} {s : Snapshot}
    (h : through m i = some s) :
    ∃ b, (earlier m 4096 i).run (first m) = .ok ((), b) ∧ snapshot (pack b) = s := by
  unfold through at h
  cases e : (earlier m 4096 i).run (first m) with
  | error _ => rw [e] at h; contradiction
  | ok pair =>
    obtain ⟨_, b⟩ := pair
    rw [e] at h
    exact ⟨b, rfl, Option.some.inj h⟩

theorem through_succ {m : Wasm.Module} {i : Nat} {s t : Snapshot}
    (h : through m i = some s) (step : advance m i s = some t) :
    through m (i+1) = some t := by
  obtain ⟨b, early, rfl⟩ := reaches h
  unfold advance at step
  cases found : m.funcs[i]? with
  | none => rw [found] at step; contradiction
  | some fn =>
    have hi := (List.getElem?_eq_some_iff.mp found).1
    have part : earlier m 4096 (i+1) = (do
        earlier m 4096 i
        compileFunction m (m.imports.length+i) fn 4096) := by
      simp only [earlier, List.take_add_one, found, Option.toList_some, functions_append,
        List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.zero_add, functions, bind_assoc,
        show ∀ x : Build Unit, (x >>= fun _ => pure ()) = x from fun x => bind_pure x]
    rw [through, part, StateT.run_bind, early]
    change ((compileFunction m (m.imports.length+i) fn 4096).run b).toOption.map
      (fun r => snapshot (pack r.2)) = some t
    rw [found, resume_snapshot] at step
    change (((compileFunction m (m.imports.length+i) fn 4096).run (pack b)).toOption >>=
      fun pair => some (snapshot pair.2)) = some t at step
    rw [function_same m (m.imports.length+i) fn 4096 b] at step
    cases act : (compileFunction m (m.imports.length+i) fn 4096).run b with
    | error _ => rw [act] at step; contradiction
    | ok pair =>
      rw [act] at step
      exact step

def finish (m : Wasm.Module) (s : Snapshot) : Option Result := do
  let b := resume s
  let entries ← (entryOffsets b (m.imports.length + m.funcs.length)).toOption
  let text ← (link b).toOption
  return ⟨text, entries, b.labels, b.links⟩

theorem build_finish {m : Wasm.Module} {s : Snapshot}
    (h : through m m.funcs.length = some s) : build m = finish m s := by
  obtain ⟨b, early, rfl⟩ := reaches h
  have pass : (generate m 4096).run (first m) = .ok ((), b) := by
    simpa only [earlier, List.take_length, generate_eq] using early
  have emitted := generate_same m 4096 (first m)
  rw [pass] at emitted
  unfold build finish
  rw [resume_snapshot]
  change ((generate m 4096).run (pack (first m))).toOption.bind _ = _
  rw [emitted]
  rfl

#print axioms through_succ
#print axioms build_finish

end LeanExe.X86.Native.Packed
