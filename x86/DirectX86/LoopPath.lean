module

public import DirectX86.RecordLoop

/-! A finite execution can have a state-dependent number of instructions.
Use a tree of nonempty fetched segments, with universal continuations
for the outcomes of Rattle's instruction rules. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

inductive Path (X : Setting) (P : IntRegs → MachineView → Prop) : IntRegs → MachineView → Prop
  | done {r v} : P r v → Path X P r v
  | more {r v n Q} : Reaches X Q (n+1) r v →
      (∀ b w, Q b w → Path X P b w) → Path X P r v

theorem Path.bind {X : Setting} {P Q : IntRegs → MachineView → Prop} {r v}
    (h : Path X P r v) (k : ∀ b w, P b w → Path X Q b w) : Path X Q r v := by
  induction h with
  | done endState => exact k _ _ endState
  | more run _ ih => exact .more run ih

theorem Path.halts {X : Setting} {P : IntRegs → MachineView → Prop} {r v}
    (h : Path X P r v) (k : ∀ b w, P b w → Halts X b w) : Halts X r v := by
  induction h with
  | done endState => exact k _ _ endState
  | more run _ ih => exact run.halts ih

structure Layout where
  start : Nat
  pre : List Byte
  first : List UInt8
  middle : List UInt8
  last : List UInt8
  post : List Byte
  sp : U64
  n : Nat

def Layout.text (l : Layout) :=
  l.pre ++ ((l.first ++ l.middle ++ l.last).map UInt8.toBitVec ++ l.post)

def Layout.Here (l : Layout) (X : Setting) (offset : Nat) (ws : Words) :=
  At X l.start l.text l.sp l.n ws (l.pre.length+offset)

structure Valid (m : Wasm.Module) (l : Layout) : Prop where
  first : l.first.length = 86
  body : l.middle.length = 1104
  last : l.last.length = 82
  room : 15 ≤ l.n
  entry : Entry m l.first
  back : ∀ ps ls ws, List.length ps = 1 → List.length ls = 12 →
    ls[8]? = some (.i64 (ws 9)) → ∃ f, BackEdge m f l.last ps ls l.n ws

def tested (ws : Words) := compared (args ws) 13

theorem Valid.enter {m : Wasm.Module} {l : Layout} {X : Setting} {r v ws}
    (h : Valid m l) (entry : l.Here X 0 ws r v) :
    let cont := ws 9 < ws 6
    Path X (fun b w => l.Here X (if cont then 86 else 1272) (tested ws) b w ∧
      Keeps r b ∧ Outside X l.sp l.n v w) r v := by
  have next := h.entry.2.2.2.2 l.n ws h.room X l.start l.sp r v l.pre
    (l.middle.map UInt8.toBitVec ++ (l.last.map UInt8.toBitVec ++ l.post))
    (by simp only [List.length_append, List.length_map, h.body, h.last]; omega)
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc, Nat.add_zero] at entry ⊢
  by_cases lt : ws 9 < ws 6
  · have yes : ge (ws 9) (ws 6) = 0 := ite_eq_right (show ¬ws 9 ≥ ws 6 from Nat.not_le.mpr lt)
    simp only [yes, ↓reduceIte, lt] at next ⊢
    exact .more (next entry) (fun _ _ out => .done out)
  · have no : ge (ws 9) (ws 6) ≠ 0 := by
      rw [ge, ite_eq_left (show ws 9 ≥ ws 6 from Nat.le_of_not_lt lt)]
      decide
    simp only [no, ↓reduceIte, lt] at next ⊢
    exact .more (next entry) (fun _ _ out => .done out)

theorem Valid.again {m : Wasm.Module} {l : Layout} {X : Setting} {r v ws}
    (h : Valid m l) (last : ReturnsTo l.n ws (advanced ws).words l.last 11 1190)
    (atEnd : l.Here X 1190 ws r v) :
    Reaches X (fun b w => l.Here X 0 (advanced ws).words b w ∧
      Keeps r b ∧ Outside X l.sp l.n v w) 11 r v := by
  have next := last X l.start l.sp r v (l.pre ++ (l.first ++ l.middle).map UInt8.toBitVec)
    l.post (by simp [h.first, h.body])
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc, List.length_append,
    List.length_map, h.first, h.body, Nat.add_zero] at atEnd next ⊢
  rw [Nat.add_sub_cancel] at next
  exact next atEnd

#print axioms Path.halts
#print axioms Valid.enter
#print axioms Valid.again

end LeanExe.X86.Loop
