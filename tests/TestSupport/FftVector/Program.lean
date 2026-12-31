module

public import Verified.Wasi.ProcessTotalLoop
public import LeanExe.ProofKit.Sequencing
public import Interpreter.Wasm.Wp.Atomic
public import TestSupport.FftVector.Butterfly
public import Interpreter.Wasm.Wp.Block
public import Interpreter.Wasm.Wp.Call

@[expose] public section

/-! Three counted loops over stages, blocks, and butterflies.  Each inner call meets `HasButterfly`. -/

namespace FftVector

open Wasm Wasm.Simd

variable {α : Type} {m : Module} {env : HostEnv α} {s : Store α} {l : Locals}
  {body rest : Program} {Q : Assertion α} {i n : Nat}

def Next (I : Nat → Store α → Locals → Prop) (i n : Nat) : Assertion α
  | .Break 0 s l => i < n ∧ l.values = [] ∧ I i s l
  | .Fallthrough s l => i = n ∧ l.values = [] ∧ I i s l
  | _ => False

theorem counted (I : Nat → Store α → Locals → Prop) (hi : i < n)
    (stack : l.values = []) (first : I i s l)
    (step : ∀ j s l, j < n → I j s l → wp m body (Next I (j + 1) n) s l env)
    (done : ∀ s l, I n s l → wp m rest Q s l env) :
    wp m (.loop 0 0 body :: rest) Q s l env := by
  let inv := fun j s (l : Locals) => j < n ∧ l.values = [] ∧ I j s l
  let rel := measure (fun j => n - j)
  apply wp_append (first := [.loop 0 0 body])
  apply wp_loop_ghost inv rel.rel rel.wf (ghost := i) ⟨hi, stack, first⟩
  rintro j st loc ⟨hj, empty, h⟩
  apply wp.conseq (h := step j st loc hj h)
  intro c ok
  rw [empty]
  cases c with
  | Fallthrough st after =>
    obtain ⟨rfl, eq, next⟩ := ok
    unfold GhostLoopPost
    rw [← eq]
    exact done st after next
  | Break k st after =>
    cases k with
    | zero =>
      obtain ⟨lt, eq, next⟩ := ok
      unfold GhostLoopPost
      rw [← eq]
      exact ⟨j + 1, ⟨lt, eq, next⟩, show n - (j + 1) < n - j from by omega⟩
    | succ k => exact False.elim ok
  | _ => exact False.elim ok

theorem wp_continue {I : Nat → Store α → Locals → Prop}
    {a b : UInt32} (branch : a < b ↔ i < n) (bound : i ≤ n)
    (stack : l.values = []) (inv : I i s l) :
    wp m [.br_if 0] (Next I i n) s {l with values := [.i32 (if a < b then 1 else 0)]} env := by
  have clean : { l with values := [] } = l := by rw [← stack]
  by_cases more : i < n
  · rw [ite_eq_left (branch.mpr more), wp_br_if_cons]
    exact ⟨more, rfl, clean.symm ▸ inv⟩
  · rw [ite_eq_right (mt branch.mp more), wp_br_if_cons]
    apply wp_nil.mpr
    exact ⟨by omega, rfl, clean.symm ▸ inv⟩

end FftVector

namespace FftVector

open Wasm Wasm.Simd

def inner : Program :=
  [.localGet 6, .localGet 6, .localGet 4, .add, .localGet 8, .call 0,
   .localGet 8, .localGet 5, .add, .localSet 8,
   .localGet 6, .const 32, .add, .localTee 6, .localGet 7, .ltU, .br_if 0]

def blockEnd : Program :=
  [.localGet 6, .localGet 4, .add, .localTee 6, .localGet 3, .ltU, .br_if 0]

def blocks : Program :=
  .localGet 1 :: .localSet 8 ::
  .localGet 6 :: .localGet 4 :: .add :: .localSet 7 :: .loop 0 0 inner :: blockEnd

def levelEnd : Program :=
  [.localGet 5, .extendUI32, .constI64 1, .shrUI64, .wrapI64, .localSet 5,
   .localGet 4, .localGet 4, .add, .localTee 4, .localGet 2, .ltU, .br_if 0]

def levels : Program :=
  .localGet 0 :: .localSet 6 :: .loop 0 0 blocks :: levelEnd

def prepare : Program :=
  [.localGet 0, .localGet 2, .add, .localSet 3,
   .const 32, .localSet 4,
   .localGet 2, .extendUI32, .constI64 2, .shrUI64, .wrapI64, .localSet 5,
   .localGet 4, .localGet 2, .ltU]

def stages : Wasm.Function :=
  { params := [.i32, .i32, .i32]
    locals := List.replicate 6 .i32
    body := prepare ++ [.iff 0 0 [.loop 0 0 levels] []]
    typeIdx := some 0 }

def regs (p w len top half step i stop tw : UInt32) : Locals :=
  ⟨arguments p w len, [.i32 top, .i32 half, .i32 step, .i32 i, .i32 stop, .i32 tw], []⟩

def shr (x : UInt32) (bits : UInt64) := UInt32.ofNat ((x.toNat >>> bits.toNat) % 4294967296)

variable {α : Type} {m : Module} {env : HostEnv α} {s : Store α}
  {Q : Assertion α} {p w len top half step i stop tw : UInt32} {a b c d t : C}

structure HasButterfly (m : Wasm.Module) : Prop where
  imports : m.imports = []
  calls : ∀ {α : Type} {env : HostEnv α} {s : Store α} {p q w : UInt32} {a b c d t : C},
    Holds s p a b → Holds s q c d → Factor s w t →
    TerminatesWith env m 0 s (arguments p q w).reverse
      (fun last vs => last = output s p q a b c d t ∧ vs = [])

theorem vector_code (empty : m.imports = []) (code : m.funcs[0]? = some butterfly) :
    HasButterfly m := by
  refine ⟨empty, ?_⟩
  intro α env s p q w a b c d t left right phase
  apply Runs.terminatesWith
  apply Runs.of_wp_entry_for (f := butterfly) (by simpa using code) _ (by simp [empty])
  show wp m (butterfly.body ++ []) _ s (butterfly.toLocals (arguments p q w)) env
  rw [wp_butterfly left right phase, wp_nil]
  exact ⟨rfl, rfl⟩

theorem wp_inner (code : HasButterfly m)
    (left : Holds s i a b) (right : Holds s (half + i) c d) (phase : Factor s tw t)
    (cont : wp m [.br_if 0] Q (output s i (half + i) a b c d t)
      {regs p w len top half step (32 + i) stop (step + tw) with
        values := [.i32 (if 32 + i < stop then 1 else 0)]} env) :
    wp m inner Q s (regs p w len top half step i stop tw) env := by
  simp [inner, regs, arguments]
  refine wp_call_tw (code.calls left right phase) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simpa [regs, arguments, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

theorem wp_blocks
    (cont : wp m (.loop 0 0 inner :: blockEnd) Q s
      (regs p w len top half step i (half + i) w) env) :
    wp m blocks Q s (regs p w len top half step i stop tw) env := by
  simpa [blocks, regs, arguments, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

theorem wp_blockEnd
    (cont : wp m [.br_if 0] Q s {regs p w len top half step (half + i) stop tw with
        values := [.i32 (if half + i < top then 1 else 0)]} env) :
    wp m blockEnd Q s (regs p w len top half step i stop tw) env := by
  simpa [blockEnd, regs, arguments, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

theorem wp_levels
    (cont : wp m (.loop 0 0 blocks :: levelEnd) Q s
      (regs p w len top half step p stop tw) env) :
    wp m levels Q s (regs p w len top half step i stop tw) env := by
  simpa [levels, regs, arguments, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

theorem wp_levelEnd
    (cont : wp m [.br_if 0] Q s {regs p w len top (half + half) (shr step 1) i stop tw with
        values := [.i32 (if half + half < len then 1 else 0)]} env) :
    wp m levelEnd Q s (regs p w len top half step i stop tw) env := by
  simpa [levelEnd, regs, arguments, shr, List.getElem?_cons_zero, List.getElem?_cons_succ] using cont

theorem wp_prepare
    (cont : wp m (if (32 : UInt32) < len then [.loop 0 0 levels] else [])
      (fun c => match c with
        | .Fallthrough f l => Q (.Fallthrough f { l with values := [] })
        | .Break 0 f l => Q (.Fallthrough f { l with values := [] })
        | .Break (n+1) f l => Q (.Break n f l)
        | other => Q other)
      s (regs p w len (len + p) 32 (shr len 2) 0 0 0) env) :
    wp m stages.body Q s (stages.toLocals (arguments p w len)) env := by
  simp [stages, prepare, arguments, Wasm.Function.toLocals, ValueType.zero]
  refine wp_iff_cons (vs := []) (c := if (32 : UInt32) < len then 1 else 0) rfl ?_
  simp [regs, arguments, shr] at cont ⊢
  refine wp.conseq (fun c h => ?_) cont
  cases c with
  | Break k _ _ => cases k <;> exact h
  | _ => exact h

end FftVector
