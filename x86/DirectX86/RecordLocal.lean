module

public import DirectX86.RecordSegment
public import DirectX86.LocalFlow

/-! Two portions of the release loop which update a local. The child
pointer has just been loaded in the first. The second computes and
stores the next slot index and leaves the operand stack empty. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link

def reuseProgram : Wasm.Program := [.localSet 10, .localGet 10]

def reuseBytes := pushLocal 13 10 ++ pushLocal 10 13

def reloaded (ws : Words) : Point :=
  let b := (initialPoint ws).written 13 10 false
  b.push 13 (ws 13)

def advanceProgram : Wasm.Program := [.localGet 9, .constI64 1, .addI64, .localSet 9]

def advanceBytes :=
  ((pushLocal 9 13 ++ pushLiteral 1 14) ++ block .add 13) ++ pushLocal 13 9

def advanced (ws : Words) : Point :=
  ⟨[], [], put (put (put (put ws 13 (ws 9)) 14 1) 13 (ws 9 + 1)) 9 (ws 9 + 1)⟩

theorem reuse_local (c : Context) (ws : Words)
    (shape : c.f.locals = List.replicate 13 .i64) (base : c.base = 0)
    (params : c.params.length = 1) (locals : c.locals.length = 12) (room : 14 ≤ c.n) :
    Flow c ((initialPoint ws).top 13) (reloaded ws) c.params
      (c.locals.set 9 (.i64 (ws 13))) reuseProgram reuseBytes 14 4 := by
  let a := initialPoint ws
  let b := a.written 13 10 false
  let ls := c.locals.set 9 (.i64 (ws 13))
  let new := c.update c.params ls
  have set := Flow.write (c := c) (a := a) (ps := c.params) (ls := ls)
    (i := 10) (src := 13) false (by rw [shape]; rfl) (by rw [base]; exact Nat.zero_le _)
    (by rw [shape]; rfl) (by omega) (by decide)
    (by simp [Point.source, Wasm.Locals.set?, params, locals, ls, a, initialPoint, Point.top])
    (by decide +kernel)
  have get := Segment.localGet (c := new) (a := b) (i := 10) (dst := 13)
    (by change c.f.locals[10]? = _; rw [shape]; rfl)
    (by
      change (Wasm.Locals.mk c.params ls []).get 10 = some (.i64 (ws 13))
      simp [Wasm.Locals.get, params, ls, locals])
    (by change c.f.locals.length + 0 = _; rw [shape]; rfl)
    (by change 13 < c.n; omega) (by decide) (by decide +kernel)
  exact set.append get.flow

theorem advance_local (c : Context) (ws : Words)
    (shape : c.f.locals = List.replicate 13 .i64) (base : c.base = 0)
    (params : c.params.length = 1) (locals : c.locals.length = 12)
    (idx : c.locals[8]? = some (.i64 (ws 9))) (room : 15 ≤ c.n) :
    Flow c (initialPoint ws) (advanced ws) c.params
      (c.locals.set 8 (.i64 (ws 9 + 1))) advanceProgram advanceBytes 15 10 := by
  let a := initialPoint ws
  let b := a.push 13 (ws 9)
  let d := b.push 14 1
  let u : Point := {a with words := d.words}
  let next := put d.words 13 (ws 9 + 1)
  have read := Segment.localGet (c := c) (a := a) (i := 9) (dst := 13)
    (by rw [shape]; rfl)
    (by simpa [Point.source, params, locals, a, initialPoint] using idx)
    (by rw [shape]; rfl) (by omega) (by decide) (by decide +kernel)
  have one := Segment.literal (c := c) (a := b) (dst := 14) 1
    (by rw [shape]; rfl) (by omega) (by decide) (by decide +kernel)
  have add := Segment.binary (c := c) (dst := 13) .add u
    (by rw [base]; exact Nat.zero_le _) (by rw [shape]; rfl) (by omega) (by decide +kernel)
  have write := Flow.write (c := c) (a := initialPoint next) (ps := c.params)
    (ls := c.locals.set 8 (.i64 (ws 9 + 1))) (i := 9) (src := 13) false
    (by rw [shape]; rfl) (by rw [base]; exact Nat.zero_le _)
    (by rw [shape]; rfl) (by omega) (by decide)
    (by simp [Point.source, Wasm.Locals.set?, params, locals, next, initialPoint, Point.top, put])
    (by decide +kernel)
  exact ((read.append one).append add).flow.append write

#print axioms reuse_local
#print axioms advance_local

end LeanExe.X86.Slot
