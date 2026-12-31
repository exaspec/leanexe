module

public import TestSupport.FftVector.Lanes
public import LeanExe.Pipeline.Aborts
public import LeanExe.ProofKit.Memory

@[expose] public section

/-! A radix-two butterfly on two independent complex rows, with one shared twiddle factor. -/

namespace FftVector

open Wasm Wasm.Simd

def fetch : Program :=
  [.localGet 0, .v128Load 0, .localSet 3,
   .localGet 0, .v128Load 16, .localSet 4,
   .localGet 1, .v128Load 0, .localSet 5,
   .localGet 1, .v128Load 16, .localSet 6,
   .localGet 2, .v128LoadSplat 64 0, .localSet 7,
   .localGet 2, .v128LoadSplat 64 8, .localSet 8]

def product : Program :=
  [.localGet 5, .localGet 7, .vBinOp (.fMul .f64x2),
   .localGet 6, .localGet 8, .vBinOp (.fMul .f64x2),
   .vBinOp (.fAdd .f64x2), .localSet 9,
   .localGet 6, .localGet 7, .vBinOp (.fMul .f64x2),
   .localGet 5, .localGet 8, .vBinOp (.fMul .f64x2),
   .vBinOp (.fSub .f64x2), .localSet 10]

def save : Program :=
  [.localGet 0, .localGet 3, .localGet 9, .vBinOp (.fAdd .f64x2), .v128Store 0,
   .localGet 0, .localGet 4, .localGet 10, .vBinOp (.fAdd .f64x2), .v128Store 16,
   .localGet 1, .localGet 3, .localGet 9, .vBinOp (.fSub .f64x2), .v128Store 0,
   .localGet 1, .localGet 4, .localGet 10, .vBinOp (.fSub .f64x2), .v128Store 16]

def butterfly : Wasm.Function :=
  { params := [.i32, .i32, .i32]
    locals := List.replicate 8 .v128
    body := fetch ++ product ++ save
    typeIdx := some 0 }

abbrev C := Float × Float

def upper (a b t : C) : C :=
  (a.1 + (b.1 * t.1 + b.2 * t.2), a.2 + (b.2 * t.1 - b.1 * t.2))

def lower (a b t : C) : C :=
  (a.1 - (b.1 * t.1 + b.2 * t.2), a.2 - (b.2 * t.1 - b.1 * t.2))

def arguments (p q w : UInt32) : List Value := [.i32 p, .i32 q, .i32 w]

def put (s : Store α) (p : UInt32) (a b : C) : Store α :=
  write (write s p a.1.toBits b.1.toBits) (p + 16) a.2.toBits b.2.toBits

def output (s : Store α) (p q : UInt32) (a b c d t : C) : Store α :=
  put (put s p (upper a c t) (upper b d t)) q (lower a c t) (lower b d t)

structure Holds (s : Store α) (p : UInt32) (a b : C) : Prop where
  room : p.toNat + 32 ≤ s.mem.pages * 65536
  real : read s p = lanes a.1 b.1
  imag : read s (p + 16) = lanes a.2 b.2

structure Factor (s : Store α) (w : UInt32) (t : C) : Prop where
  room : w.toNat + 16 ≤ s.mem.pages * 65536
  real : s.mem.read64 w = t.1.toBits
  imag : s.mem.read64 (w + 8) = t.2.toBits

variable {α : Type} {m : Module} {s : Store α} {env : HostEnv α} {rest : Program}
  {Q : Assertion α} {p q w : UInt32} {a b c d t : C}

def fetched (a b c d t : C) : List Value :=
  [.v128 (lanes a.1 b.1), .v128 (lanes a.2 b.2),
   .v128 (lanes c.1 d.1), .v128 (lanes c.2 d.2),
   .v128 (lanes t.1 t.1), .v128 (lanes t.2 t.2), .v128 0, .v128 0]

private theorem wp_fetch (left : Holds s p a b) (right : Holds s q c d) (phase : Factor s w t) :
    wp m (fetch ++ rest) Q s (butterfly.toLocals (arguments p q w)) env ↔
    wp m rest Q s ⟨arguments p q w, fetched a b c d t, []⟩ env := by
  have rp := left.room
  have rq := right.room
  have rw := phase.room
  simp (disch := simp only [UInt32.toNat_ofNat] <;> omega) [fetch, butterfly, arguments, Wasm.Function.toLocals, ValueType.zero,
    fetched, List.getElem?_cons_zero, List.getElem?_cons_succ,
    load, splat, left.real, left.imag, right.real, right.imag, phase.real, phase.imag, lanes]

def calculated (a b c d t : C) : List Value :=
  [.v128 (lanes a.1 b.1), .v128 (lanes a.2 b.2),
   .v128 (lanes c.1 d.1), .v128 (lanes c.2 d.2),
   .v128 (lanes t.1 t.1), .v128 (lanes t.2 t.2),
   .v128 (lanes (c.1 * t.1 + c.2 * t.2) (d.1 * t.1 + d.2 * t.2)),
   .v128 (lanes (c.2 * t.1 - c.1 * t.2) (d.2 * t.1 - d.1 * t.2))]

private theorem wp_product :
    wp m (product ++ rest) Q s ⟨arguments p q w, fetched a b c d t, []⟩ env ↔
    wp m rest Q s ⟨arguments p q w, calculated a b c d t, []⟩ env := by
  simp [product, arguments, fetched, calculated, binary, mul, add, sub]

theorem wp_store {l h : Float} {u off : UInt32} {params locals vs : List Value}
    (fits : u.toNat + off.toNat + 16 ≤ s.mem.pages * 65536) :
    wp m (.v128Store off :: rest) Q s ⟨params, locals, .v128 (lanes l h) :: .i32 u :: vs⟩ env ↔
    wp m rest Q (write s (u + off) l.toBits h.toBits) ⟨params, locals, vs⟩ env :=
  store fits

theorem write_pages {u : UInt32} {l h : UInt64} :
    (write s u l h).mem.pages = s.mem.pages := rfl

private theorem wp_save (rp : p.toNat + 32 ≤ s.mem.pages * 65536)
    (rq : q.toNat + 32 ≤ s.mem.pages * 65536) :
    wp m (save ++ rest) Q s ⟨arguments p q w, calculated a b c d t, []⟩ env ↔
    wp m rest Q (output s p q a b c d t) ⟨arguments p q w, calculated a b c d t, []⟩ env := by
  simp (disch := simp only [write_pages, UInt32.toNat_ofNat] <;> omega)
    [save, arguments, calculated, binary, add, sub, wp_store, output, put, upper, lower,
      List.getElem?_cons_zero, List.getElem?_cons_succ]

theorem wp_butterfly (left : Holds s p a b) (right : Holds s q c d) (phase : Factor s w t) :
    wp m (butterfly.body ++ rest) Q s (butterfly.toLocals (arguments p q w)) env ↔
    wp m rest Q (output s p q a b c d t) ⟨arguments p q w, calculated a b c d t, []⟩ env := by
  change wp m (fetch ++ product ++ save ++ rest) _ _ _ _ ↔ _
  rw [List.append_assoc, List.append_assoc, wp_fetch left right phase, wp_product,
    wp_save left.room right.room]

end FftVector

namespace FftVector

open Wasm Wasm.Simd

theorem unpack {α : Type} {s : Store α} {p : UInt32} {a b : Float}
    (h : read s p = lanes a b) :
    s.mem.read64 p = a.toBits ∧ s.mem.read64 (p + 8) = b.toBits := by
  have e := congrArg (Simd.toLanes 64) h
  simp only [read, lanes, to_pair, List.cons.injEq, and_true] at e
  exact ⟨UInt64.toNat_inj.mp e.1, UInt64.toNat_inj.mp e.2⟩

variable {α : Type} {m : Module} {s : Store α} {env : HostEnv α} {rest : Program}
  {Q : Assertion α}

theorem loadWord {i off : UInt32} {params locals vs : List Value}
    (fits : i.toNat + off.toNat + 8 ≤ s.mem.pages * 65536) :
    wp m (.load64 off :: rest) Q s ⟨params, locals, .i32 i :: vs⟩ env ↔
    wp m rest Q s ⟨params, locals, .i64 (s.mem.read64 (i + off)) :: vs⟩ env := by
  rw [wp_load64_cons]
  simp only [gt_iff_lt, not_lt.mpr fits, ↓reduceIte]

theorem storeWord {i off : UInt32} {v : UInt64} {params locals vs : List Value}
    (fits : i.toNat + off.toNat + 8 ≤ s.mem.pages * 65536) :
    wp m (.store64 off :: rest) Q s ⟨params, locals, .i64 v :: .i32 i :: vs⟩ env ↔
    wp m rest Q {s with mem := s.mem.write64 (i + off) v} ⟨params, locals, vs⟩ env := by
  rw [wp_store64_cons]
  simp only [gt_iff_lt, not_lt.mpr fits, ↓reduceIte]

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open LeanExe.ProofKit.Memory

variable {α : Type} {s : Store α} {p q w : UInt32} {a b c d t : C}

def apart (p : UInt32) (n : Nat) (q : UInt32) (m : Nat) : Prop :=
  p.toNat + n ≤ q.toNat ∨ q.toNat + m ≤ p.toNat

private theorem addr8 (h : p.toNat + 16 ≤ 2 ^ 32) :
    (p + 8).toNat = p.toNat + 8 := by
  simp only [UInt32.toNat_add, UInt32.reduceToNat]
  omega

private theorem addr16 (h : p.toNat + 32 ≤ 2 ^ 32) :
    (p + 16).toNat = p.toNat + 16 := by
  simp only [UInt32.toNat_add, UInt32.reduceToNat]
  omega

theorem write_pair (s : Store α) (l h : UInt64) (hp : p.toNat + 16 ≤ 2 ^ 32) :
    read (write s p l h) p = pair l h := by
  have off := addr8 hp
  simp only [read, write]
  rw [read64_write64_disjoint _ _ _ _ (.inl off.ge), read64_write64, read64_write64]

theorem write_word (s : Store α) (l h : UInt64) (hp : p.toNat + 16 ≤ 2 ^ 32)
    (hy : apart p 16 q 8) : (write s p l h).mem.read64 q = s.mem.read64 q := by
  have := addr8 hp
  unfold apart at hy
  simp only [write]
  rw [read64_write64_disjoint _ _ _ _ (by omega), read64_write64_disjoint _ _ _ _ (by omega)]

theorem write_read (s : Store α) (l h : UInt64) (hp : p.toNat + 16 ≤ 2 ^ 32)
    (hq : q.toNat + 16 ≤ 2 ^ 32) (hy : apart p 16 q 16) :
    read (write s p l h) q = read s q := by
  have := addr8 hq
  unfold apart at hy
  rw [read, write_word _ _ _ hp (by unfold apart; omega),
    write_word _ _ _ hp (by unfold apart; omega)]
  rfl

theorem put_here (s : Store α) (a b : C) (hp : p.toNat + 32 ≤ 2 ^ 32)
    (room : p.toNat + 32 ≤ s.mem.pages * 65536) : Holds (put s p a b) p a b := by
  have := addr16 hp
  constructor
  · exact room
  · rw [put, write_read _ _ _ (by omega) (by omega) (by unfold apart; omega)]
    exact write_pair _ _ _ (by omega)
  · exact write_pair _ _ _ (by omega)

theorem Holds.put_away (h : Holds s p a b) (c d : C)
    (hp : p.toNat + 32 ≤ 2 ^ 32) (hq : q.toNat + 32 ≤ 2 ^ 32) (hy : apart p 32 q 32) :
    Holds (put s q c d) p a b := by
  have := addr16 hp
  have hq' := addr16 hq
  unfold apart at hy
  refine ⟨h.room, ?_, ?_⟩
  · rw [put, write_read _ _ _ (by omega) (by omega) (by unfold apart; omega),
      write_read _ _ _ (by omega) (by omega) (by unfold apart; omega), h.real]
  · rw [put, write_read _ _ _ (by omega) (by omega) (by unfold apart; omega),
      write_read _ _ _ (by omega) (by omega) (by unfold apart; omega), h.imag]

theorem Factor.put_away (h : Factor s w t) (a b : C)
    (hw : w.toNat + 16 ≤ 2 ^ 32) (hp : p.toNat + 32 ≤ 2 ^ 32) (hy : apart w 16 p 32) :
    Factor (put s p a b) w t := by
  have := addr8 hw
  have hp' := addr16 hp
  unfold apart at hy
  refine ⟨h.room, ?_, ?_⟩
  · rw [put, write_word _ _ _ (by omega) (by unfold apart; omega),
      write_word _ _ _ (by omega) (by unfold apart; omega), h.real]
  · rw [put, write_word _ _ _ (by omega) (by unfold apart; omega),
      write_word _ _ _ (by omega) (by unfold apart; omega), h.imag]

theorem put_outside (s : Store α) (a b : C) (hp : p.toNat + 32 ≤ 2 ^ 32)
    (i : Nat) (hi : i < p.toNat ∨ p.toNat + 32 ≤ i) :
    (put s p a b).mem.bytes i = s.mem.bytes i := by
  have p8 := addr8 (p := p) (by omega)
  have p16 := addr16 hp
  have p24 := addr8 (p := p + 16) (by omega)
  simp only [put, write]
  iterate 4 rw [write64_bytes_outside _ _ _ (by omega)]

end FftVector
