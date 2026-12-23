module

public import DirectX86.PackedControl
public import DirectX86.CompileStages

@[expose] public section

namespace LeanExe.X86.Native.Packed

private def step : ForInStep ByteArray → ForInStep PackedText
  | .done b => .done (PackedText.pack b)
  | .yield b => .yield (PackedText.pack b)

private theorem loop {α : Type} (xs : List α) (x : ByteArray)
    {f : α → ByteArray → Except String (ForInStep ByteArray)}
    {g : α → PackedText → Except String (ForInStep PackedText)}
    (same : ∀ a b, g a (PackedText.pack b) = (f a b).map step) :
    forIn xs (PackedText.pack x) g = (forIn xs x f).map PackedText.pack := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons, List.forIn_cons, same]
    cases f a x with
    | error _ => rfl
    | ok r => cases r with
      | done b => rfl
      | yield b => exact ih b

theorem link_same (b : Builder) :
    link (pack b) = (link b).map PackedText.pack := by
  simp only [link, pack, ← Array.forIn_toList, bind_pure]
  apply loop
  rintro ⟨i, l⟩ c
  simp only [TextBuffer.size, PackedText.pack]
  repeat' first | rfl | contradiction | split
  rename_i target _ _ _ room
  have h : i+4 ≤ c.size := of_decide_eq_true (Bool.and_eq_true_iff.mp room).1
  have eq := PackedText.pack_put32 c i (((target : Int) - (i+4 : Nat)) % 2^32).toNat h
  exact congrArg (fun v => Except.ok (ForInStep.yield v)) eq.symm

structure Result where
  text : PackedText
  entries : Array Nat
  labels : Array (Option Nat)
  links : Array (Nat × Label)
  deriving DecidableEq

def build (m : Wasm.Module) : Option Result := do
  let n := m.imports.length + m.funcs.length
  let (_, b) ← ((generate (B := PackedText) m 4096).run
    { labels := Array.replicate n none }).toOption
  let es ← (entryOffsets b n).toOption
  let text ← (link b).toOption
  return ⟨text, es, b.labels, b.links⟩

def result (xs : List UInt8 × List Nat × List (Option Nat) × List (Nat × Label)) : Result :=
  ⟨⟨xs.1.length, FileNat.natOfBytes xs.1⟩, xs.2.1.toArray, xs.2.2.1.toArray, xs.2.2.2.toArray⟩

theorem build_eq (m : Wasm.Module) :
    build m = (generated m).map result := by
  let n := m.imports.length + m.funcs.length
  let init : Builder := { labels := Array.replicate n none }
  have gen := generate_same m 4096 init
  simp only [build, generated]
  change ((generate m 4096).run (pack init)).toOption.bind _ =
    Option.map result (((generate m 4096).run init).toOption.bind _)
  rw [gen]
  cases (generate m 4096).run init with
  | error _ => rfl
  | ok r =>
    obtain ⟨_, b⟩ := r
    have table : entryOffsets (pack b) n = entryOffsets b n := rfl
    dsimp only [n] at table
    simp only [Except.map, Except.toOption, Option.bind_some, table, link_same]
    cases entryOffsets b (m.imports.length+m.funcs.length) <;> cases link b <;> rfl

#print axioms link_same
#print axioms build_eq

end LeanExe.X86.Native.Packed
