module

public import DirectX86.Det
public import DirectX86.StackExpr

/-! All seven source instructions and all twenty fetched instructions
of the determinant body. The caller supplies four argument words. -/

@[expose] public section

namespace LeanExe.X86.Det
open LeanExe.X86.Slot

def code : List UInt8 :=
  pushLocal 0 4 ++ pushLocal 3 5 ++ block .mul 4 ++
    pushLocal 1 5 ++ pushLocal 2 6 ++ block .mul 5 ++ block .sub 4

def context (f : Native.Frame) (ws : Words) : Context :=
  ⟨source, f, 0, 7, [.i64 (ws 0), .i64 (ws 1), .i64 (ws 2), .i64 (ws 3)], []⟩

def input (ws : Words) : Point := ⟨[], [], ws⟩

def value (ws : Words) : UInt64 := ws 0 * ws 3 - ws 1 * ws 2

def output (ws : Words) : Point :=
  let first := put (put (put ws 4 (ws 0)) 5 (ws 3)) 4 (ws 0 * ws 3)
  let second := put (put (put first 5 (ws 1)) 6 (ws 2)) 5 (ws 1 * ws 2)
  ⟨[.i64], [.i64 (value ws)], put second 4 (value ws)⟩

theorem saved (ws : Words) : (output ws).words 4 = value ws := by rfl

theorem segment (f : Native.Frame) (locals : f.locals = fn.params) (ws : Words) :
    Segment (context f ws) (input ws) (output ws) fn.body code 7 20 := by
  let ctx := context f ws
  have shape : ctx.f.locals = [.i64, .i64, .i64, .i64] := locals
  let a := input ws
  let b := a.push 4 (ws 0)
  let d := b.push 5 (ws 3)
  let p := ({a with words := d.words} : Point).push 4 (ws 0 * ws 3)
  let q := p.push 5 (ws 1)
  let r := q.push 6 (ws 2)
  let t := ({p with words := r.words} : Point).push 5 (ws 1 * ws 2)
  have get0 := Segment.localGet (c := ctx) (a := a) (i := 0) (dst := 4)
    (by rw [shape]; rfl) rfl (by rw [shape]; rfl) (by change _ < 7; decide) (by decide) (by decide +kernel)
  have get3 := Segment.localGet (c := ctx) (a := b) (i := 3) (dst := 5)
    (by rw [shape]; rfl) rfl (by rw [shape]; rfl) (by change _ < 7; decide) (by decide) (by decide +kernel)
  have first := Segment.binary (c := ctx) (dst := 4) .mul {a with words := d.words}
    (Nat.zero_le _) (by rw [shape]; rfl) (by change _ < 7; decide) (by decide +kernel)
  have get1 := Segment.localGet (c := ctx) (a := p) (i := 1) (dst := 5)
    (by rw [shape]; rfl) rfl (by rw [shape]; rfl) (by change _ < 7; decide) (by decide) (by decide +kernel)
  have get2 := Segment.localGet (c := ctx) (a := q) (i := 2) (dst := 6)
    (by rw [shape]; rfl) rfl (by rw [shape]; rfl) (by change _ < 7; decide) (by decide) (by decide +kernel)
  have second := Segment.binary (c := ctx) (dst := 5) .mul {p with words := r.words}
    (Nat.zero_le _) (by rw [shape]; rfl) (by change _ < 7; decide) (by decide +kernel)
  have sub := Segment.binary (c := ctx) (dst := 4) .sub {a with words := t.words}
    (Nat.zero_le _) (by rw [shape]; rfl) (by change _ < 7; decide) (by decide +kernel)
  exact (((((get0.append get3).append first).append get1).append get2).append second).append sub

#print axioms segment

/-- The same body as an expression certificate. This check fixes no
argument values. Its frame capacity also works for larger callers. -/
def expression : Slot.Expr :=
  .bin .sub (.bin .mul (.read 0) (.read 3)) (.bin .mul (.read 1) (.read 2))

theorem certificate :
    expression.program = fn.body ∧ expression.bytes 4 = code ∧
      expression.accepts fn.params 7 4 = true ∧
      expression.accepts fn.params 6 4 = false ∧
      expression.peak 4 = 7 ∧ expression.steps = 20 := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, rfl, rfl⟩
  simp only [expression, Expr.bytes, code, List.append_assoc]

/-- A second way to obtain the native interval from the syntax,
independent of the intermediate points of the manual construction. -/
theorem from_expression (ws : Words) :
    ∃ us, us 4 = value ws ∧ (∀ i, i < 4 → us i = ws i) ∧ Interval 7 ws us code 20 := by
  let f : Native.Frame := ⟨0, 0, 0, 0, 0, 0, fn.params, fn.results⟩
  have env : Expr.Locals (context f ws) ws := by
    intro i ty
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ty
    change i < 4 at lt
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨_, same, ok, _, _, count⟩ := certificate
  have done := expression.correct (context f ws) (input ws) 4 rfl rfl env ok
  rw [← same, ← count]
  exact done.2.2.2

#print axioms from_expression

end LeanExe.X86.Det
