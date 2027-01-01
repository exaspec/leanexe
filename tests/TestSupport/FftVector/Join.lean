module

public import TestSupport.FftVector.Decimation
public import TestSupport.FftVector.Inverse

@[expose] public section

/-! The last stage combines the two lanes of one row in place. -/

namespace FftVector.Single

open Wasm Wasm.Simd
open LeanExe.ProofKit.F64Bits LeanExe.ProofKit.F64Convert

def adjust (back : Bool) (n : Float) (z : C) := if back then image true n z else z

def fetch : Program :=
  [.localGet 0, .load64 0, .f64ReinterpretI64, .localSet 4,
   .localGet 0, .load64 8, .f64ReinterpretI64, .localSet 5,
   .localGet 0, .load64 16, .f64ReinterpretI64, .localSet 6,
   .localGet 0, .load64 24, .f64ReinterpretI64, .localSet 7,
   .localGet 1, .load64 0, .f64ReinterpretI64, .localSet 8,
   .localGet 1, .load64 8, .f64ReinterpretI64, .localSet 9]

def product : Program :=
  [.localGet 5, .localGet 8, .f64Mul, .localGet 7, .localGet 9, .f64Mul, .f64Add,
   .localGet 7, .localGet 8, .f64Mul, .localGet 5, .localGet 9, .f64Mul, .f64Sub,
   .localSet 9, .localSet 8]

def storePart (back imag : Bool) (op : Instruction) (offset : UInt32) : Program :=
  [.localGet 0] ++ (if back && imag then [.f64Const 0x8000000000000000] else []) ++
    [.localGet (if imag then 6 else 4), .localGet (if imag then 9 else 8), op] ++
    (if back && imag then [.f64Sub] else []) ++
    (if back then [.localGet 3, .f64Div] else []) ++ [.i64ReinterpretF64, .store64 offset]

def save (back : Bool) : Program :=
  storePart back false .f64Add 0 ++ storePart back false .f64Sub 8 ++
    storePart back true .f64Add 16 ++ storePart back true .f64Sub 24

def advance : Program :=
  [.localGet 1, .const 16, .add, .localSet 1,
   .localGet 0, .const 32, .add, .localTee 0, .localGet 2, .ltU, .br_if 0]

def row (back : Bool) := fetch ++ (product ++ (save back ++ advance))

def finish (back : Bool) : Wasm.Function :=
  { params := butterfly.params
    locals := List.replicate 7 .f64
    typeIdx := some 0
    body := [.localGet 2, .extendUI32, .constI64 4, .shrUI64, .f64ConvertI64U, .localSet 3,
      .localGet 0, .localGet 2, .add, .localSet 2, .loop 0 0 (row back)] }

def lengthFloat (len : UInt32) : Float := (UInt64.ofNat len.toNat >>> (4 : UInt64)).toFloat

structure Scratch where
  ar : UInt64 := 0
  br : UInt64 := 0
  ai : UInt64 := 0
  bi : UInt64 := 0
  cr : UInt64 := 0
  ci : UInt64 := 0

def regs (p w top : UInt32) (n : Float) (r : Scratch) : Locals :=
  ⟨arguments p w top, [.f64 n.toBits, .f64 r.ar, .f64 r.br, .f64 r.ai, .f64 r.bi, .f64 r.cr, .f64 r.ci], []⟩

def loaded (a b t : C) : Scratch :=
  ⟨a.1.toBits, b.1.toBits, a.2.toBits, b.2.toBits, t.1.toBits, t.2.toBits⟩

def done (a b t : C) : Scratch :=
  loaded a b (b.1 * t.1 + b.2 * t.2, b.2 * t.1 - b.1 * t.2)

variable {α : Type} {m : Module} {s : Store α} {env : HostEnv α} {rest : Program}
  {Q : Assertion α} {p w top len : UInt32} {n : Float} {a b t : C} {r : Scratch} {back : Bool}

private theorem wp_fetch (h : Holds s p a b) (f : Factor s w t) :
    wp m (fetch ++ rest) Q s (regs p w top n r) env ↔
    wp m rest Q s (regs p w top n (loaded a b t)) env := by
  have hp := h.room
  have hw := f.room
  obtain ⟨a0, b0⟩ := unpack h.real
  obtain ⟨a1, b1⟩ := unpack h.imag
  simp only [UInt32.add_assoc, UInt32.reduceAdd] at b1
  simp (disch := simp only [UInt32.toNat_ofNat] <;> omega)
    [loadWord, -wp_load64_cons, fetch, regs, arguments, loaded,
      List.getElem?_cons_zero, List.getElem?_cons_succ, a0, b0, a1, b1, f.real, f.imag]

private theorem wp_product :
    wp m (product ++ rest) Q s (regs p w top n (loaded a b t)) env ↔
    wp m rest Q s (regs p w top n (done a b t)) env := by
  simp [product, regs, arguments, done, loaded, f64Mul, f64Add, f64Sub, toBits_mul, toBits_add, toBits_sub]

private theorem wp_save (hp : p.toNat + 32 ≤ s.mem.pages * 65536) :
    wp m (save back ++ rest) Q s (regs p w top n (done a b t)) env ↔
    wp m rest Q (put s p (adjust back n (upper a b t)) (adjust back n (lower a b t)))
      (regs p w top n (done a b t)) env := by
  cases back <;> simp (disch := simp only [UInt32.toNat_ofNat, Mem.write64_pages] <;> omega)
    [storeWord, -wp_store64_cons, save, storePart, arguments, regs, done, loaded, adjust, image,
      f64Add, f64Sub, f64Div, toBits_add, toBits_sub, toBits_neg, toBits_div, put, write,
      upper, lower, UInt32.add_assoc, List.getElem?_cons_zero, List.getElem?_cons_succ]

theorem wp_row (h : Holds s p a b) (f : Factor s w t)
    (next : wp m [.br_if 0] Q
      (put s p (adjust back n (upper a b t)) (adjust back n (lower a b t)))
      {regs (32 + p) (16 + w) top n (done a b t) with
       values := [.i32 (if 32 + p < top then 1 else 0)]} env) :
    wp m (row back) Q s (regs p w top n r) env := by
  rw [row, wp_fetch h f, wp_product, wp_save h.room]
  simpa [advance, regs, arguments] using next

theorem wp_finish (next : wp m [.loop 0 0 (row back)] Q s
    (regs p w (len + p) (lengthFloat len) {}) env) :
    wp m (finish back).body Q s ((finish back).toLocals (arguments p w len)) env := by
  simp [finish, butterfly, Wasm.Function.toLocals, ValueType.zero, arguments, regs,
    lengthFloat, toBits_toFloat, f64ConvertI64U] at next ⊢
  exact next

end FftVector.Single
