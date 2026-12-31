module

public import Interpreter.Wasm.Simd
public import LeanExe.ProofKit.F64Bits
public import Interpreter.Wasm.Wp.Atomic

@[expose] public section

/-! Two binary64 words in a v128, from little-endian memory through Talos lane operations. -/

namespace FftVector

open Wasm Wasm.Simd LeanExe.ProofKit.F64Bits

def pair (a b : UInt64) : V128 := b.toBitVec ++ a.toBitVec

theorem to_pair (a b : UInt64) : toLanes 64 (pair a b) = [a.toNat, b.toNat] := by
  change [getLane 64 0 (pair a b), getLane 64 1 (pair a b)] = _
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  unfold pair getLane
  rw [BitVec.toNat_append_eq_mul_add]
  simp only [UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, Nat.zero_mul, Nat.one_mul,
    pow_zero, Nat.div_one]
  simp only [List.cons.injEq, and_true]
  constructor <;> omega

theorem of_pair (a b : UInt64) : ofLanes 64 [a.toNat, b.toNat] = pair a b := by
  simp only [ofLanes, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.shiftLeft_zero, Nat.zero_or, Nat.or_comm]
  change BitVec.ofNat 128 (pair a b).toNat = pair a b
  simp

theorem zip_pair (f : UInt64 → UInt64 → UInt64) (a b c d : UInt64) :
    zipLanes 64 (f64LaneBin f) (pair a b) (pair c d) = pair (f a c) (f b d) := by
  rw [zipLanes, to_pair, to_pair]
  simp [f64LaneBin, of_pair]

def lanes (a b : Float) : V128 := pair a.toBits b.toBits

theorem add (a b c d : Float) :
    (BinOp.fAdd .f64x2).eval (lanes a b) (lanes c d) = lanes (a + c) (b + d) := by
  simp only [lanes, toBits_add]
  exact zip_pair Wasm.IEEE64.add _ _ _ _

theorem sub (a b c d : Float) :
    (BinOp.fSub .f64x2).eval (lanes a b) (lanes c d) = lanes (a - c) (b - d) := by
  simp only [lanes, toBits_sub]
  exact zip_pair Wasm.IEEE64.sub _ _ _ _

theorem mul (a b c d : Float) :
    (BinOp.fMul .f64x2).eval (lanes a b) (lanes c d) = lanes (a * c) (b * d) := by
  simp only [lanes, toBits_mul]
  exact zip_pair Wasm.IEEE64.mul _ _ _ _

end FftVector

namespace FftVector

open Wasm Wasm.Simd

variable {α : Type} {m : Module} {st : Store α} {env : HostEnv α} {rest : Program}
  {Q : Assertion α} {params locals vs : List Value}

theorem binary {op : Wasm.Simd.BinOp} {a b : V128} :
    wp m (.vBinOp op :: rest) Q st ⟨params, locals, .v128 b :: .v128 a :: vs⟩ env ↔
    wp m rest Q st ⟨params, locals, .v128 (op.eval a b) :: vs⟩ env := by
  apply wp_of_exec_eq_succ
  intro fuel
  simp only [exec, execOne.eq_def]

def read (s : Store α) (a : UInt32) : V128 :=
  pair (s.mem.read64 a) (s.mem.read64 (a + 8))

theorem load {a off : UInt32} (fits : a.toNat + off.toNat + 16 ≤ st.mem.pages * 65536) :
    wp m (.v128Load off :: rest) Q st ⟨params, locals, .i32 a :: vs⟩ env ↔
    wp m rest Q st ⟨params, locals, .v128 (read st (a + off)) :: vs⟩ env := by
  apply wp_of_exec_eq_succ
  intro fuel
  have packed (l h : UInt64) : BitVec.ofNat 128 (l.toNat + h.toNat * 2 ^ 64) = pair l h := by
    rw [Nat.add_comm, ← show (pair l h).toNat = h.toNat * 2 ^ 64 + l.toNat from
      BitVec.toNat_append_eq_mul_add h.toBitVec l.toBitVec]
    simp
  simp only [exec, execOne.eq_def, not_lt.mpr fits, ↓reduceIte, packed, read]

theorem splat {a off : UInt32} (fits : a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536) :
    wp m (.v128LoadSplat 64 off :: rest) Q st ⟨params, locals, .i32 a :: vs⟩ env ↔
    wp m rest Q st ⟨params, locals, .v128 (pair (st.mem.read64 (a + off))
      (st.mem.read64 (a + off))) :: vs⟩ env := by
  apply wp_of_exec_eq_succ
  intro fuel
  have rep (x : UInt64) : ofLanes 64 (List.replicate (128 / 64) x.toNat) = pair x x :=
    of_pair x x
  simp only [exec, execOne.eq_def, show 128 / 64 = 2 from rfl, show 64 / 8 = 8 from rfl,
    not_lt.mpr fits, ↓reduceIte, rep]

def write (s : Store α) (a : UInt32) (l h : UInt64) : Store α :=
  { s with mem := (s.mem.write64 a l).write64 (a + 8) h }

theorem store {a off : UInt32} {l h : UInt64}
    (fits : a.toNat + off.toNat + 16 ≤ st.mem.pages * 65536) :
    wp m (.v128Store off :: rest) Q st ⟨params, locals, .v128 (pair l h) :: .i32 a :: vs⟩ env ↔
    wp m rest Q (write st (a + off) l h) ⟨params, locals, vs⟩ env := by
  have bits : (pair l h).toNat = h.toNat * 2 ^ 64 + l.toNat :=
    BitVec.toNat_append_eq_mul_add h.toBitVec l.toBitVec
  have small : l.toNat < 2 ^ 64 := l.toBitVec.isLt
  have lo : (pair l h).toNat % 2 ^ 64 = l.toNat := by omega
  have hi : (pair l h).toNat / 2 ^ 64 = h.toNat := by omega
  apply wp_of_exec_eq_succ
  intro fuel
  simp only [exec, execOne.eq_def, not_lt.mpr fits, ↓reduceIte, lo, hi, UInt64.ofNat_toNat, write]

end FftVector
