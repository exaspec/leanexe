module

public import DirectX86.FlowCall
public import DirectX86.MutableSum
public import DirectX86.WordStream

/-! The general stack compiler stores the sum into the first parameter
and reads it back. The expression recognizer cannot erase that update. -/

@[expose] public section

namespace LeanExe.X86.MutableSum
open LeanExe.X86.Slot LeanExe.X86.Link LeanExe.X86.Native

def code :=
  (((pushLocal 0 2 ++ pushLocal 1 3) ++ block .add 2) ++ pushLocal 2 0) ++ pushLocal 0 2

def total (ws : Words) := ws 0 + ws 1

def updated (ws : Words) := put (put (put ws 2 (ws 0)) 3 (ws 1)) 2 (total ws)

def finalWords (ws : Words) := put (put (updated ws) 0 (total ws)) 2 (total ws)

theorem general : selected source 0 2 = none ∧ recognize fn = none := ⟨rfl, rfl⟩

theorem body (ws : Words) :
    Flow (callee source 2 5 ws) ⟨[], [], ws⟩ ⟨[.i64], [.i64 (total ws)], finalWords ws⟩
      [.i64 (total ws), .i64 (ws 1)] [] fn.body code 4 12 := by
  let c := callee source 2 5 ws
  let a : Point := ⟨[], [], ws⟩
  let b := a.push 2 (ws 0)
  let u : Point := ⟨[], [], (b.push 3 (ws 1)).words⟩
  let d : Point := ⟨[], [], updated ws⟩
  let ps := [Wasm.Value.i64 (total ws), .i64 (ws 1)]
  have acc := Segment.localGet (c := c) (a := a) (i := 0) (dst := 2)
    rfl rfl rfl (show 2 < 5 by decide) (by decide) (by decide +kernel)
  have val := Segment.localGet (c := c) (a := b) (i := 1) (dst := 3)
    rfl rfl rfl (show 3 < 5 by decide) (by decide) (by decide +kernel)
  have add := Segment.binary (c := c) (dst := 2) .add u
    (Nat.le_refl _) rfl (show 3 < 5 by decide) (by decide +kernel)
  have save := Flow.write (c := c) (a := d) (ps := ps) (ls := [])
    (i := 0) (src := 2) false rfl (Nat.le_refl _) rfl (show 2 < 5 by decide) (by decide)
    rfl (by decide +kernel)
  have get := Segment.localGet (c := c.update ps []) (a := d.written 2 0 false)
    (i := 0) (dst := 2) rfl rfl rfl (show 2 < 5 by decide) (by decide) (by decide +kernel)
  exact (((acc.append val).append add).flow.append save).append get.flow

theorem flow : WordFlow source fn 5 2 4 12 code :=
  ⟨rfl, rfl, rfl, fun ws => ⟨finalWords ws, _, body ws⟩⟩

theorem step (seed x : UInt64) : WordResult source 0 2 (pairWords seed x) (seed+x) := by
  refine ⟨0, ?_⟩
  intro α fuel st env
  have run := (body (pairWords seed x)).exec fuel st env
  change Wasm.exec (fuel+1) source st (fn.toLocals (arguments 2 (pairWords seed x))) fn.body env =
    .Fallthrough st ⟨[.i64 (seed+x), .i64 x], [], [.i64 (seed+x)]⟩ at run
  have len : fn.numParams = (arguments 2 (pairWords seed x)).reverse.length := rfl
  have idx : source.funcs[0]? = some fn := rfl
  have no : source.imports[0]? = none := rfl
  simp only [Wasm.run, no, show 0 - source.imports.length = 0 from rfl, idx, len,
    List.take_length, List.reverse_reverse, run, show fn.results = [.i64] from rfl,
    List.length_cons, List.length_nil, List.drop_length, List.append_nil, List.take_succ_cons,
    List.take_zero]

#print axioms general
#print axioms body
#print axioms flow
#print axioms step

end LeanExe.X86.MutableSum
