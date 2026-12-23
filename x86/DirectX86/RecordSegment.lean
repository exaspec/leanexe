module

public import DirectX86.RecordLower
public import DirectX86.SegmentOps

/-! Instantiate the compositional stack rules on the five-instruction
record prefix. A continuation retains the entire updated frame. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link

def initialPoint (ws : Words) : Point := ⟨[], [], ws⟩

def finalPoint (ws : Words) : Point :=
  ⟨[.i64], [.i64 (ws 3 + ws 9 * 8)], put (put (ready ws) 14 (ws 9 * 8)) 13 (ws 3 + ws 9 * 8)⟩

theorem record_segment (c : Context) (ws : Words)
    (shape : c.f.locals = List.replicate 13 .i64)
    (base : c.base = 0) (room : 16 ≤ c.n)
    (obj : ((initialPoint ws).source c).get 3 = some (.i64 (ws 3)))
    (idx : ((initialPoint ws).source c).get 9 = some (.i64 (ws 9))) :
    Segment c (initialPoint ws) (finalPoint ws) addressProgram addressBytes 16 14 := by
  let a := initialPoint ws
  let b := a.push 13 (ws 3)
  let d := b.push 14 (ws 9)
  let e := d.push 15 8
  let u : Point := {b with words := e.words}
  let v : Point := {a with words := put e.words 14 (ws 9 * 8)}
  have get3 := Segment.localGet (c := c) (a := a) (i := 3) (dst := 13)
    (by rw [shape]; rfl) obj (by rw [shape]; rfl) (by omega) (by decide) (by decide +kernel)
  have get9 := Segment.localGet (c := c) (a := b) (i := 9) (dst := 14)
    (by rw [shape]; rfl) idx (by rw [shape]; rfl) (by omega) (by decide) (by decide +kernel)
  have width := Segment.literal (c := c) (a := d) (dst := 15) 8
    (by rw [shape]; rfl) (by omega) (by decide) (by decide +kernel)
  have mul := Segment.binary (c := c) (dst := 14) .mul u
    (by rw [base]; exact Nat.zero_le _) (by rw [shape]; rfl) (by omega) (by decide +kernel)
  have add := Segment.binary (c := c) (dst := 13) .add v
    (by rw [base]; exact Nat.zero_le _) (by rw [shape]; rfl) (by omega) (by decide +kernel)
  rw [bytes_eq]
  exact (((get3.append get9).append width).append mul).append add

#print axioms record_segment

def ChildSegment (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start : Nat) : Prop :=
  LoweredChild src m o e start ∧
  ∃ code, locate o e .code = some code ∧
    ∀ (f : Native.Frame) (ps ls : List Wasm.Value) (n : Nat) (ws : Words),
      (m.funcs[1]?).map (fun fn => fn.params ++ fn.locals) = some f.locals →
      16 ≤ n →
      (Wasm.Locals.mk ps ls []).get 3 = some (.i64 (ws 3)) →
      (Wasm.Locals.mk ps ls []).get 9 = some (.i64 (ws 9)) →
      Segment ⟨m, f, 0, n, ps, ls⟩ (initialPoint ws) (finalPoint ws)
        addressProgram (e.bytes (code+start) 105) 16 14

theorem LoweredChild.segment {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start : Nat}
    (h : LoweredChild src m o e start) : ChildSegment src m o e start := by
  obtain ⟨code, found, same, shape, _⟩ := h.2
  refine ⟨h, code, found, fun f ps ls n ws locals room obj idx => ?_⟩
  rw [← same]
  exact record_segment _ ws (Option.some.inj (locals.symm.trans shape)) rfl room obj idx

#print axioms LoweredChild.segment

end LeanExe.X86.Slot
