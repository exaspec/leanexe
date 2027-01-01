module

public import TestSupport.FftVector.Invariant
public import TestSupport.FftVector.Layout

@[expose] public section

/-! The inner loop, the block loop, and the stage loop implement the Lean transform after bit reversal. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

variable {α : Type} {J : Job α} {s : Store α} {d j b k : Nat}
  {m : Wasm.Module} {env : HostEnv α} {Q : Assertion α} {rest : Program}
  {stop tw i : UInt32}

def Layout.registers (P : Layout) (j : Nat) (delta i stop tw : UInt32) :=
  regs (u P.base) (u P.phase) P.len P.top (width j) delta i stop tw

def Layout.innerRegs (P : Layout) (d j b k : Nat) :=
  P.registers j (stride d) (P.cursor j b k) (P.stop j b) (P.tw d k)

def InnerInv (J : Job α) (d j b k : Nat) (s : Store α) (l : Locals) :=
  AtWorker J d j (worker j b k) s ∧ l = J.layout.innerRegs d j b k

def BlockInv (J : Job α) (d j b : Nat) (s : Store α) (l : Locals) :=
  AtWorker J d j (worker j b 0) s ∧
  ∃ stop tw, l = J.layout.registers j (stride d) (J.layout.cursor j b 0) stop tw

def LevelInv (J : Job α) (j : Nat) (s : Store α) (l : Locals) :=
  AtLevel J j s ∧ ∃ i stop tw, l = J.layout.registers j (J.layout.increment j) i stop tw

theorem inner_step (code : HasButterfly m) (height : J.layout.m = d + j + 1)
    (hb : b < 2 ^ d) (hk : k < 2 ^ j) (h : AtWorker J d j (worker j b k) s) :
    wp m inner (Next (InnerInv J d j b) (k + 1) (2 ^ j)) s (J.layout.innerRegs d j b k) env := by
  have hw : k * 2 ^ d < 2 ^ J.layout.m / 2 := by rw [height]; exact phase_lt hk
  have right := h.get hb hk (show 1 < 2 by decide)
  unfold Job.atPoint at right
  rw [← J.layout.other] at right
  unfold Layout.innerRegs Layout.registers
  apply wp_inner (i := J.layout.cursor j b k) (tw := J.layout.tw d k)
    code (h.get hb hk (show 0 < 2 by decide)) right (h.phases _ hw)
  rw [J.layout.other, J.layout.step, J.layout.nextTw]
  apply wp_continue (l := J.layout.innerRegs d j b (k + 1)) (J.layout.within height hb hk)
    hk rfl
  exact ⟨h.advance height hb hk, rfl⟩

theorem block_step (code : HasButterfly m) (height : J.layout.m = d + j + 1)
    (hb : b < 2 ^ d) (h : AtWorker J d j (worker j b 0) s) :
    wp m blocks (Next (BlockInv J d j) (b + 1) (2 ^ d)) s
      (J.layout.registers j (stride d) (J.layout.cursor j b 0) stop tw) env := by
  apply wp_blocks
  rw [J.layout.stop_eq]
  apply counted (InnerInv J d j b) (show 0 < 2 ^ j by positivity) rfl
  · refine ⟨h, ?_⟩
    rw [Layout.innerRegs, J.layout.firstTw]
    rfl
  · rintro k st loc hk ⟨h, rfl⟩
    exact inner_step code height hb hk h
  · rintro st loc ⟨h, rfl⟩
    apply wp_blockEnd
    change wp m [.br_if 0] _ _ {regs _ _ _ _ _ _ (width j + J.layout.stop j b) _ _ with
      values := [.i32 (if width j + J.layout.stop j b < J.layout.top then 1 else 0)]} _
    rw [J.layout.nextBlock]
    apply wp_continue (l := regs _ _ _ _ _ _ _ _ _) (J.layout.prior height hb) hb rfl
    have next : worker j b (2 ^ j) = worker j (b + 1) 0 := by unfold worker; ring
    rw [next] at h
    exact ⟨h, _, _, rfl⟩

theorem level_step (code : HasButterfly m) (hj : j < J.layout.m) (h : AtLevel J j s) :
    wp m levels (Next (LevelInv J) (j + 1) J.layout.m) s
      (J.layout.registers j (J.layout.increment j) i stop tw) env := by
  let d := J.layout.m - (j + 1)
  have height : J.layout.m = d + j + 1 := by unfold d; omega
  rw [Layout.stride_eq height]
  apply wp_levels
  apply counted (BlockInv J d j) (show 0 < 2 ^ d by positivity) rfl
  · refine ⟨?_, stop, tw, ?_⟩
    · simpa only [worker, Nat.zero_mul, Nat.add_zero] using h.start height
    · rw [J.layout.first]
      rfl
  · rintro b st loc hb ⟨h, a, z, rfl⟩
    exact block_step code height hb h
  · rintro st loc ⟨h, a, z, rfl⟩
    rw [← Layout.stride_eq height]
    apply wp_levelEnd
    rw [twice, Layout.halve hj]
    apply wp_continue (l := regs _ _ _ _ _ _ _ _ _) (J.layout.smaller hj) hj rfl
    have past : worker j (2 ^ d) 0 = 2 ^ (d + j) := by rw [worker, pow_add, Nat.add_zero]
    rw [past] at h
    exact ⟨h.finish height, _, _, _, rfl⟩

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

def Layout.args (P : Layout) := arguments (u P.base) (u P.phase) P.len

variable {α : Type} {J : Job α} {s : Store α} {m : Wasm.Module} {env : HostEnv α}
  {Q : Assertion α}

theorem wp_stages (code : HasButterfly m) (h : AtLevel J 0 s)
    (done : ∀ last (l : Locals), AtLevel J J.layout.m last → l.values = [] → Q (.Fallthrough last l)) :
    wp m stages.body Q s (stages.toLocals J.layout.args) env := by
  unfold Layout.args
  apply wp_prepare
  rw [J.layout.cap_eq, J.layout.init_step]
  have cond : 32 < J.layout.len ↔ 0 < J.layout.m := J.layout.smaller (Nat.zero_le _)
  by_cases active : 0 < J.layout.m
  · rw [ite_eq_left (cond.mpr active)]
    apply counted (LevelInv J) active rfl
    · exact ⟨h, 0, 0, 0, rfl⟩
    · rintro j st loc hj ⟨atJ, i, stop, tw, rfl⟩
      exact level_step code hj atJ
    · rintro last loc ⟨atM, i, stop, tw, rfl⟩
      apply wp_nil.mpr
      exact done last _ atM rfl
  · rw [ite_eq_right (mt cond.mp active)]
    apply wp_nil.mpr
    apply done _ _ _ rfl
    rwa [show J.layout.m = 0 by omega]

structure HasStages (m : Wasm.Module) : Prop extends HasButterfly m where
  stage : m.funcs[1]? = some stages

theorem stages_run (code : HasStages m) (env : HostEnv α) (h : AtLevel J 0 s) :
    Runs false env m 1 s J.layout.args.reverse
      (fun last vs => AtLevel J J.layout.m last ∧ vs = []) := by
  apply Runs.of_wp_entry_for (f := stages) (by simpa [code.imports] using code.stage) _
    (by simp [code.imports])
  show wp m stages.body _ s (stages.toLocals J.layout.args) env
  apply wp_stages code.toHasButterfly h
  intro last l level _
  exact ⟨level, rfl⟩

def Rows (P : Layout) (s : Store α) (x y : Array Float) : Prop :=
  ∀ i < 2 ^ P.m, Holds s (P.data i) (sample x i) (sample y i)

def Table (P : Layout) (s : Store α) (tw : Array C) : Prop :=
  ∀ i < 2 ^ P.m / 2, Factor s (P.coef i) tw[i]!

theorem stages_core (code : HasStages m) (env : HostEnv α) (P : Layout) (x y : Array Float)
    (rows : Rows P s (copy x P.m) (copy y P.m)) (tab : Table P s (table P.m)) :
    Runs false env m 1 s P.args.reverse
      (fun last vs => Frame P s last ∧ Table P last (table P.m) ∧ vs = [] ∧
        Rows P last (core x P.m) (core y P.m)) := by
  let D : Job α := ⟨P, s, copy x P.m, copy y P.m, table P.m⟩
  have start : AtLevel D 0 s := ⟨⟨⟨rfl, rfl, fun _ _ => rfl⟩, tab⟩, rows⟩
  apply (stages_run code env start).mono
  rintro last vs ⟨atEnd, rfl⟩
  exact ⟨atEnd.toFrame, atEnd.phases, rfl, atEnd.data⟩

end FftVector
