module

public import DirectX86.SegmentOps

/-! A recursive certificate for the actual stack compiler. Checking an
expression uses only its syntax, the local types and available slots.
The execution theorem quantifies over argument and scratch words. -/

@[expose] public section

open X86.Demo
namespace LeanExe.X86.Slot

inductive Expr where
  | read (i : Nat)
  | lit (x : UInt64)
  | bin (op : BinOp) (left right : Expr)

namespace Expr

def eval (ws : Words) : Expr → UInt64
  | .read i => ws i
  | .lit x => x
  | .bin op l r => result op (l.eval ws) (r.eval ws)

def program : Expr → Wasm.Program
  | .read i => [.localGet i]
  | .lit x => [.constI64 x]
  | .bin op l r => l.program ++ r.program ++ [source op]

def bytes (dst : Nat) : Expr → List UInt8
  | .read i => pushLocal i dst
  | .lit x => pushLiteral x dst
  | .bin op l r => l.bytes dst ++ r.bytes (dst+1) ++ block op dst

def steps : Expr → Nat
  | .read _ | .lit _ => 2
  | .bin _ l r => l.steps + r.steps + 4

def peak (dst : Nat) : Expr → Nat
  | .read _ | .lit _ => dst + 1
  | .bin _ l r => max (max (l.peak dst) (r.peak (dst+1))) (dst+2)

def accepts (types : Native.Stack) (n dst : Nat) : Expr → Bool
  | .read i =>
    (match types[i]? with | some .i64 => true | _ => false) &&
    dst < n && 8*(dst+1) < 2^31 &&
    checkFill ((pushLocal i dst).map UInt8.toBitVec) 0 dst (.localWord i)
  | .lit x =>
    dst < n && 8*(dst+1) < 2^31 &&
    checkFill ((pushLiteral x dst).map UInt8.toBitVec) 0 dst (.literal x)
  | .bin op l r =>
    l.accepts types n dst && r.accepts types n (dst+1) &&
    dst+1 < n && verified op dst

def Locals (c : Context) (ws : Words) : Prop :=
  ∀ i, c.f.locals[i]? = some .i64 →
    (Wasm.Locals.mk c.params c.locals []).get i = some (.i64 (ws i))

structure Produced (a b : Point) (dst : Nat) (x : UInt64) : Prop where
  types : b.types = .i64 :: a.types
  values : b.values = .i64 x :: a.values
  word : b.words dst = x
  earlier : ∀ i, i < dst → b.words i = a.words i

theorem pushed (a : Point) (dst : Nat) (x : UInt64) :
    Produced a (a.push dst x) dst x := by
  refine ⟨rfl, rfl, by simp [Point.push, put], fun i lt => ?_⟩
  simp [Point.push, put, Nat.ne_of_lt lt]

theorem operands_eq {a b d : Point} {dst : Nat} {x y : UInt64}
    (left : Produced a b dst x) (right : Produced b d (dst+1) y) :
    operands {a with words := d.words} dst = d := by
  unfold operands
  simp only [right.word, right.earlier dst (Nat.lt_succ_self dst), left.word,
    ← left.types, ← right.types, ← left.values, ← right.values]

theorem simulate (e : Expr) (c : Context) (ws : Words) (env : Locals c ws)
    (a : Point) (dst : Nat) (base : c.base ≤ a.types.length)
    (pos : c.f.locals.length + a.types.length = dst)
    (locals : ∀ i, i < c.f.locals.length → a.words i = ws i)
    (ok : e.accepts c.f.locals c.n dst = true) :
    ∃ b, Produced a b dst (e.eval ws) ∧
      Segment c a b e.program (e.bytes dst) (e.peak dst) e.steps := by
  induction e generalizing a dst with
  | read i =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ty, room⟩, fits⟩, enc⟩ := ok
    have lookup : c.f.locals[i]? = some .i64 := by split at ty <;> first | assumption | contradiction
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp lookup
    have get : (a.source c).get i = some (.i64 (a.words i)) := by
      rw [locals i lt]
      exact env i lookup
    rw [eval, ← locals i lt]
    exact ⟨_, pushed _ _ _, Segment.localGet lookup get pos room fits enc⟩
  | lit x =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨_, pushed _ _ _, Segment.literal x pos ok.1.1 ok.1.2 ok.2⟩
  | bin op l r ihl ihr =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨vl, vr⟩, room⟩, enc⟩ := ok
    obtain ⟨b, left, first⟩ := ihl a dst base pos locals vl
    have plen : b.types.length = a.types.length + 1 := by rw [left.types]; rfl
    have keep : ∀ i, i < c.f.locals.length → b.words i = ws i :=
      fun i lt => (left.earlier i (by omega)).trans (locals i lt)
    obtain ⟨d, right, second⟩ := ihr b (dst+1) (by omega) (by omega) keep vr
    have last := Segment.binary (c := c) op {a with words := d.words} base pos room enc
    rw [operands_eq left right] at last
    simp only [right.word, right.earlier dst (Nat.lt_succ_self dst), left.word] at last
    refine ⟨_, ?_, (first.append second).append last⟩
    have post := pushed {a with words := d.words} dst (result op (l.eval ws) (r.eval ws))
    refine ⟨rfl, rfl, post.word, fun i lt => ?_⟩
    exact (post.earlier i lt).trans ((right.earlier i (by omega)).trans (left.earlier i lt))

#print axioms simulate

theorem peak_le {e : Expr} {types : Native.Stack} {n dst : Nat}
    (ok : e.accepts types n dst = true) : e.peak dst ≤ n := by
  induction e generalizing dst with
  | read i =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.2
  | lit x =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1
  | bin op l r ihl ihr =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ihl ok.1.1.1, ihr ok.1.1.2⟩, ok.1.2⟩

/-- One certificate yields the exact lowering and the two executions.
Only the initial locals need agree. The program may be embedded at
any starting operand height, with arbitrary scratch contents. -/
theorem correct (e : Expr) (c : Context) (a : Point) (dst : Nat)
    (base : c.base = a.types.length) (pos : c.f.locals.length + a.types.length = dst)
    (env : Locals c a.words) (ok : e.accepts c.f.locals c.n dst = true) :
    e.peak dst ≤ c.n ∧
    (∀ (depth : Nat) (targets : List Native.Target) (builder : Native.Builder),
      (Native.sequence c.m c.f (depth+1) targets a.types e.program).run builder =
        .ok (some (.i64 :: a.types), extend builder (e.bytes dst) (e.peak dst))) ∧
    (∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
      Wasm.exec (fuel+1) c.m st (a.source c) e.program host =
        .Fallthrough st ⟨c.params, c.locals, .i64 (e.eval a.words) :: a.values⟩) ∧
    ∃ ws, ws dst = e.eval a.words ∧ (∀ i, i < dst → ws i = a.words i) ∧
      Interval c.n a.words ws (e.bytes dst) e.steps := by
  obtain ⟨b, out, run⟩ := simulate e c a.words env a dst (Nat.le_of_eq base) pos (fun _ _ => rfl) ok
  refine ⟨peak_le ok, ?_, ?_, b.words, out.word, out.earlier, run.native⟩
  · intro depth targets builder
    rw [run.lower base, out.types]
  · intro α fuel st host
    rw [run.exec, Point.source, out.values]

#print axioms correct

end Expr
end LeanExe.X86.Slot
