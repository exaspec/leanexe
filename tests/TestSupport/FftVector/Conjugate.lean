module

public import TestSupport.FftVector.Butterfly
public import TestSupport.FftVector.Plan
public import LeanExe.ProofKit.F64Convert

@[expose] public section

/-! Pointwise conjugation before the forward call, and conjugation and division by length after it. -/

namespace FftVector

open Wasm Wasm.Simd

open LeanExe.ProofKit.F64Bits LeanExe.ProofKit.F64Convert

def image (divide : Bool) (n : Float) (a : C) : C :=
  if divide then (a.1 / n, -a.2 / n) else (a.1, -a.2)

def edit (divide : Bool) (n : Float) (s : Store α) (i : UInt32) (a b : C) : Store α :=
  if divide then put s i (image true n a) (image true n b)
  else write s (i + 16) (-a.2).toBits (-b.2).toBits

def scaleReal (off : UInt32) : Program :=
  [.localGet 7, .localGet 7, .load64 off, .f64ReinterpretI64, .localGet 5, .f64Div,
   .i64ReinterpretF64]

def flipImag (divide : Bool) (off : UInt32) : Program :=
  [.localGet 7, .f64Const 0x8000000000000000, .localGet 7, .load64 off, .f64ReinterpretI64,
   .f64Sub] ++ (if divide then [.localGet 5, .f64Div] else []) ++ [.i64ReinterpretF64]

def visit (divide : Bool) : Program :=
  flipImag divide 24 ++ flipImag divide 16 ++
  (if divide then scaleReal 8 ++ scaleReal 0 ++ [.store64 0, .store64 8] else []) ++
  [.store64 16, .store64 24, .localGet 7, .const 32, .add, .localTee 7, .localGet 6, .ltU, .br_if 0]

def postProcess : Program :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 2,
   .localGet 0, .localSet 7, .loop 0 0 (visit true)]

def preProcess : Program :=
  [.localGet 2, .extendUI32, .constI64 5, .shrUI64, .f64ConvertI64U, .localSet 5,
   .localGet 0, .localGet 2, .add, .localSet 6,
   .localGet 0, .localSet 7, .loop 0 0 (visit false)]

def inverse : Wasm.Function :=
  { params := transform.params
    locals := [.f64, .i32, .i32]
    body := preProcess ++ postProcess
    typeIdx := some 1 }

def both (step : Wasm.Function) : Wasm.Module :=
  let arg3 : Wasm.FuncType := {params := butterfly.params, results := []}
  let arg5 : Wasm.FuncType := {params := transform.params, results := []}
  { types := [arg3, arg5]
    gcTypes := [{comp := .func arg3}, {comp := .func arg5}]
    memory := some {pagesMin := 1}
    memoryExports := [("memory", 0)]
    funcs := [step, stages, transform, inverse]
    exports := [{name := "fft", funcIdx := 2}, {name := "ifft", funcIdx := 3}] }

def inverseRegs (args : List Value) (n : Float) (top i : UInt32) : Locals :=
  ⟨args, [.f64 n.toBits, .i32 top, .i32 i], []⟩

variable {α : Type} {m : Wasm.Module} {s : Store α} {env : HostEnv α} {Q : Assertion α}
  {p w len r endR top i : UInt32} {a b : C} {divide : Bool} {n : Float}

set_option maxRecDepth 2048 in
theorem wp_visit (h : Holds s i a b)
    (next : wp m [.br_if 0] Q (edit divide n s i a b)
      {inverseRegs (args5 p w len r endR) n top (32 + i) with
        values := [.i32 (if 32 + i < top then 1 else 0)]} env) :
    wp m (visit divide) Q s (inverseRegs (args5 p w len r endR) n top i) env := by
  have cap := h.room
  obtain ⟨a0, b0⟩ := unpack h.real
  obtain ⟨a1, b1⟩ := unpack h.imag
  simp only [UInt32.add_assoc, UInt32.reduceAdd] at b1
  cases divide <;>
    simpa (disch := simp only [UInt32.toNat_ofNat, Mem.write64_pages] <;> omega)
      [visit, flipImag, scaleReal, inverseRegs, args5, List.getElem?_cons_zero, List.getElem?_cons_succ,
        loadWord, storeWord, -wp_load64_cons, -wp_store64_cons, a0, b0, a1, b1, edit, put,
        write, image, UInt32.add_assoc, toBits_neg, toBits_div, f64Sub, f64Div] using next

def lengthFloat (len : UInt32) : Float := (UInt64.ofNat len.toNat >>> (5 : UInt64)).toFloat

theorem wp_preProcess {rest : Program}
    (next : wp m (.loop 0 0 (visit false) :: rest) Q s
      (inverseRegs (args5 p w len r endR) (lengthFloat len) (len + p) p) env) :
    wp m (preProcess ++ rest) Q s (inverse.toLocals (args5 p w len r endR)) env := by
  simp [preProcess, inverse, transform, Wasm.Function.toLocals, ValueType.zero, inverseRegs, args5,
    lengthFloat, toBits_toFloat, f64ConvertI64U] at next ⊢
  exact next

theorem wp_inverse
    (next : wp m (.loop 0 0 (visit false) :: postProcess) Q s
      (inverseRegs (args5 p w len r endR) (lengthFloat len) (len + p) p) env) :
    wp m inverse.body Q s (inverse.toLocals (args5 p w len r endR)) env :=
  wp_preProcess next

theorem wp_postProcess {post : Store α → List Value → Prop}
    (run : Runs false env m 2 s (args5 p w len r endR).reverse post)
    (next : ∀ last vs, post last vs → vs = [] ∧
      wp m [.loop 0 0 (visit true)] Q last (inverseRegs (args5 p w len r endR) n top p) env) :
    wp m postProcess Q s (inverseRegs (args5 p w len r endR) n top i) env := by
  simp [postProcess, inverseRegs, args5]
  refine wp_call_tw run.terminatesWith ?_
  intro st vs h
  obtain ⟨rfl, cont⟩ := next st vs h
  simpa [inverseRegs, args5, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

open LeanExe.ProofKit.Memory

variable {α : Type} {s last : Store α} {p : UInt32} {a b : C} {i j : Nat}
  {P : Layout} {A : Plan}

theorem edit_spec (h : Holds s p a b) (limit : p.toNat + 32 ≤ 2 ^ 32)
    (divide : Bool) (n : Float) :
    let next := edit divide n s p a b
    WritesRange s next p.toNat (p.toNat + 32) ∧
    Holds next p (image divide n a) (image divide n b) := by
  have add : (p + 16).toNat = p.toNat + 16 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]
    omega
  have add' : (p + 16 + 8).toNat = p.toNat + 24 := by
    rw [UInt32.toNat_add, add]
    change (p.toNat + 16 + 8) % _ = _
    omega
  cases divide
  · refine ⟨?_, h.room, ?_, ?_⟩
    · exact (WritesRange.write64 _ (p + 16) _ _ _ (by omega) (by omega)).trans
        (WritesRange.write64 _ (p + 16 + 8) _ _ _ (by omega) (by omega))
    · simp only [edit, image, Bool.false_eq_true, ↓reduceIte]
      rw [write_read _ _ _ (by omega) (by omega) (by unfold apart; omega), h.real]
    · exact write_pair _ _ _ (by omega)
  · exact ⟨⟨rfl, rfl, fun _ hz => put_outside _ _ _ limit _ hz⟩,
      put_here _ _ _ limit h.room⟩

theorem Holds.keep (h : Holds s p a b) (limit : p.toNat + 32 ≤ 2 ^ 32)
    (w : WritesRange s last i j) (away : p.toNat + 32 ≤ i ∨ j ≤ p.toNat) :
    Holds last p a b := by
  have p8 : (p + 8).toNat = p.toNat + 8 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega
  have p16 : (p + 16).toNat = p.toNat + 16 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega
  have p24 : (p + 16 + 8).toNat = p.toNat + 24 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega
  refine ⟨w.2.1.symm ▸ h.room, ?_, ?_⟩
  · rw [read, w.read64 p (by omega), w.read64 (p+8) (by omega)]
    exact h.real
  · rw [read, w.read64 (p+16) (by omega), w.read64 (p+16+8) (by omega)]
    exact h.imag

theorem table_keep {tw : Array C} (tab : Table P s tw) (w : Frame P s last) :
    Table P last tw := by
  intro k hk
  have pos := Layout.coefIndex hk.le
  have lim := P.endPhase
  have away := P.split
  have add : (P.coef k + 8).toNat = P.phase + 16 * k + 8 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat, pos]
    omega
  have h := tab k hk
  exact ⟨w.2.1.symm ▸ h.room,
    (w.read64 _ (by omega)).trans h.real, (w.read64 _ (by omega)).trans h.imag⟩

theorem length_eq (P : Layout) : lengthFloat P.len = (UInt64.ofNat (2 ^ P.m)).toFloat := by
  have := P.cap
  rw [lengthFloat, Layout.len, nat_u (by omega)]
  congr 1
  apply UInt64.toNat_inj.mp
  have size : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]
  change 32 * 2 ^ P.m / 32 = 2 ^ P.m
  omega

end FftVector
