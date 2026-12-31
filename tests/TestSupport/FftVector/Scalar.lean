module

public import TestSupport.FftVector.Plan
public import TestSupport.FftVector.Butterfly

@[expose] public section

/-! A second implementation of `HasButterfly` using scalar binary64 arithmetic, for timing comparisons. -/

namespace FftVector

open Wasm Wasm.Simd

open LeanExe.ProofKit.F64Bits

namespace Scalar

def fetch : Program :=
  [.localGet 0, .load64 0, .f64ReinterpretI64, .localSet 3,
   .localGet 0, .load64 8, .f64ReinterpretI64, .localSet 4,
   .localGet 0, .load64 16, .f64ReinterpretI64, .localSet 5,
   .localGet 0, .load64 24, .f64ReinterpretI64, .localSet 6,
   .localGet 1, .load64 0, .f64ReinterpretI64, .localSet 7,
   .localGet 1, .load64 8, .f64ReinterpretI64, .localSet 8,
   .localGet 1, .load64 16, .f64ReinterpretI64, .localSet 9,
   .localGet 1, .load64 24, .f64ReinterpretI64, .localSet 10,
   .localGet 2, .load64 0, .f64ReinterpretI64, .localSet 11,
   .localGet 2, .load64 8, .f64ReinterpretI64, .localSet 12]

def product : Program :=
  [.localGet 7, .localGet 11, .f64Mul, .localGet 9, .localGet 12, .f64Mul, .f64Add, .localSet 13,
   .localGet 8, .localGet 11, .f64Mul, .localGet 10, .localGet 12, .f64Mul, .f64Add, .localSet 14,
   .localGet 9, .localGet 11, .f64Mul, .localGet 7, .localGet 12, .f64Mul, .f64Sub, .localSet 15,
   .localGet 10, .localGet 11, .f64Mul, .localGet 8, .localGet 12, .f64Mul, .f64Sub, .localSet 16]

def save : Program :=
  [.localGet 0, .localGet 3, .localGet 13, .f64Add, .i64ReinterpretF64, .store64 0,
   .localGet 0, .localGet 4, .localGet 14, .f64Add, .i64ReinterpretF64, .store64 8,
   .localGet 0, .localGet 5, .localGet 15, .f64Add, .i64ReinterpretF64, .store64 16,
   .localGet 0, .localGet 6, .localGet 16, .f64Add, .i64ReinterpretF64, .store64 24,
   .localGet 1, .localGet 3, .localGet 13, .f64Sub, .i64ReinterpretF64, .store64 0,
   .localGet 1, .localGet 4, .localGet 14, .f64Sub, .i64ReinterpretF64, .store64 8,
   .localGet 1, .localGet 5, .localGet 15, .f64Sub, .i64ReinterpretF64, .store64 16,
   .localGet 1, .localGet 6, .localGet 16, .f64Sub, .i64ReinterpretF64, .store64 24]

def butterfly : Wasm.Function :=
  { params := [.i32, .i32, .i32]
    locals := List.replicate 14 .f64
    body := fetch ++ product ++ save
    typeIdx := some 0 }

def fetched (a b c d t : C) : List Value :=
  [.f64 a.1.toBits, .f64 b.1.toBits, .f64 a.2.toBits, .f64 b.2.toBits,
   .f64 c.1.toBits, .f64 d.1.toBits, .f64 c.2.toBits, .f64 d.2.toBits,
   .f64 t.1.toBits, .f64 t.2.toBits, .f64 0, .f64 0, .f64 0, .f64 0]

def calculated (a b c d t : C) : List Value :=
  [.f64 a.1.toBits, .f64 b.1.toBits, .f64 a.2.toBits, .f64 b.2.toBits,
   .f64 c.1.toBits, .f64 d.1.toBits, .f64 c.2.toBits, .f64 d.2.toBits,
   .f64 t.1.toBits, .f64 t.2.toBits,
   .f64 (c.1 * t.1 + c.2 * t.2).toBits, .f64 (d.1 * t.1 + d.2 * t.2).toBits,
   .f64 (c.2 * t.1 - c.1 * t.2).toBits, .f64 (d.2 * t.1 - d.1 * t.2).toBits]

variable {α : Type} {m : Module} {s : Store α} {env : HostEnv α} {rest : Program}
  {Q : Assertion α} {p q w : UInt32} {a b c d t : C}

private theorem wp_fetch (left : Holds s p a b) (right : Holds s q c d) (phase : Factor s w t) :
    wp m (fetch ++ rest) Q s (butterfly.toLocals (arguments p q w)) env ↔
    wp m rest Q s ⟨arguments p q w, fetched a b c d t, []⟩ env := by
  have rp := left.room
  have rq := right.room
  have rw := phase.room
  obtain ⟨a0, b0⟩ := unpack left.real
  obtain ⟨a1, b1⟩ := unpack left.imag
  obtain ⟨c0, d0⟩ := unpack right.real
  obtain ⟨c1, d1⟩ := unpack right.imag
  simp only [UInt32.add_assoc, UInt32.reduceAdd] at b1 d1
  simp (disch := simp only [UInt32.toNat_ofNat] <;> omega)
    [loadWord, -wp_load64_cons, fetch, butterfly, arguments, Wasm.Function.toLocals, ValueType.zero,
    fetched, List.getElem?_cons_zero, List.getElem?_cons_succ,
    a0, b0, a1, b1, c0, d0, c1, d1, phase.real, phase.imag]

private theorem wp_product :
    wp m (product ++ rest) Q s ⟨arguments p q w, fetched a b c d t, []⟩ env ↔
    wp m rest Q s ⟨arguments p q w, calculated a b c d t, []⟩ env := by
  simp [product, arguments, fetched, calculated, f64Add, f64Sub, f64Mul, toBits_add, toBits_sub,
    toBits_mul]

set_option maxRecDepth 2048 in
private theorem wp_save (rp : p.toNat + 32 ≤ s.mem.pages * 65536)
    (rq : q.toNat + 32 ≤ s.mem.pages * 65536) :
    wp m (save ++ rest) Q s ⟨arguments p q w, calculated a b c d t, []⟩ env ↔
    wp m rest Q (output s p q a b c d t) ⟨arguments p q w, calculated a b c d t, []⟩ env := by
  simp (disch := simp only [UInt32.toNat_ofNat, Mem.write64_pages] <;> omega)
    [storeWord, -wp_store64_cons, save, arguments, calculated, f64Add, f64Sub, toBits_add, toBits_sub, output, put, write,
    upper, lower, UInt32.add_assoc, List.getElem?_cons_zero, List.getElem?_cons_succ]

theorem compatible (empty : m.imports = []) (entry : m.funcs[0]? = some butterfly) :
    HasButterfly m := by
  refine ⟨empty, ?_⟩
  intro α env s p q w a b c d t left right phase
  apply Runs.terminatesWith
  apply Runs.of_wp_entry_for (f := butterfly) (by simpa using entry) _ (by simp [empty])
  show wp m (fetch ++ product ++ (save ++ [])) _ s (butterfly.toLocals (arguments p q w)) env
  rw [List.append_assoc, wp_fetch left right phase, wp_product, wp_save left.room right.room, wp_nil]
  exact ⟨rfl, rfl⟩

end Scalar
end FftVector
