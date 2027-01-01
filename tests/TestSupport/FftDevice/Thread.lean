module

public import TestSupport.FftDevice.Load

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector Partition

structure Stage (d j : Nat) (u tw v : Nat → C) : Prop where
  bound : d+j+1 ≤ 28
  finite : ∀ i < 2^(d+j+1), FinitePair (v i)
  step : ∀ b < 2^d, ∀ k < 2^j, ∀ e < 2, v (point j b k e) =
    (if e = 0 then upper else lower) (u (point j b k 0)) (u (point j b k 1)) (tw (k * 2^d))

def launch (m : LeanExe.PTX.Module) (d j : Nat) (u tw : Nat → C)
    (out : Array UInt64) (blocks block : Nat) : Launch :=
  ⟨m, buffers (2^(d+j+1)) d j u tw, out, blocks, block⟩

variable {d j b k block blocks : Nat} {u tw v : Nat → C}

theorem Stage.prepare_runs (h : Stage d j u tw v) (hb : b < 2^d) (hk : k < 2^j)
    (pos : 0 < block) (fits : block < 2^32) :
    let n := 2^(d+j+1)
    let p := point j b k 0
    let q := point j b k 1
    Runs (threadShape (sizes n) (2*n) block (worker j b k))
      (inputOracle (buffers n d j u tw)) Local.initial prepare (Calculated p q (v p) (v q)) := by
  have hp := point_lt hb hk (show 0 < 2 by decide)
  have hq := point_lt hb hk (show 1 < 2 by decide)
  have hg := worker_lt hb hk
  have small : 2^(d+j+1) ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) h.bound
  have limit : worker j b k < 2^32 := by rw [pow_succ] at small; omega
  dsimp only
  rw [h.step b hb k hk 0 (by decide), h.step b hb k hk 1 (by decide)]
  unfold prepare
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine Runs.append (index_runs rfl pos fits limit) fun _ h₁ hr₁ => ?_
  refine Runs.append (pairs_runs h.bound hb hk h₁ hr₁ rfl (fun _ => rfl) (fun _ => rfl))
    fun _ h₂ hr₂ => ?_
  refine Runs.append (addresses_run h₂ hr₂) fun _ h₃ hr₃ => ?_
  exact Runs.append (load_runs h₃ hr₃ rfl hp hq (phase_lt hk) small)
    fun _ h₄ hr₄ => compute_runs h₄ hr₄

def Complete (L : Launch) (g p q : Nat) (x y : C) : Prop :=
  let r := L.events (inputOracle L.inputs) g
  r.2 = true ∧ writesOf r.1 = writesOf (changes p q x y)

theorem finish {L : Launch} {n g p q : Nat} {x y : C} {ss : List Nat} {pre : List Stmt}
    (inputs : L.inputs.map (·.size) = ss) (count : ss.length = 3)
    (sz : L.output.size = 2*n) (arity : L.module.inputs = 3)
    (body : L.module.body = pre ++ savePair)
    (hp : p < n) (hq : q < n) (small : n ≤ 2^28)
    (fx : FinitePair x) (fy : FinitePair y)
    (runs : Runs (threadShape ss (2*n) L.block g) (inputOracle L.inputs) Local.initial pre
      (Calculated p q x y)) : Complete L g p q x y := by
  obtain ⟨evs,l,ran,empty,hr,result⟩ := runs []
  have endRun := stores (o := inputOracle L.inputs) (s := threadShape ss (2*n) L.block g)
    result hr fx fy count rfl hp hq small evs
  simp only [Complete, Launch.events, Module.invoke, inputs, sz, count, arity, ↓reduceIte,
    body, Stmt.execList_append, ran, List.nil_append, Res.andThen, endRun, writesOf_append, empty]
  exact ⟨rfl,trivial⟩

theorem Stage.thread (h : Stage d j u tw v) (hb : b < 2^d) (hk : k < 2^j)
    (pos : 0 < block) (fits : block < 2^32)
    {out : Array UInt64} (sz : out.size = 2 * 2^(d+j+1)) :
    let L := launch kernel d j u tw out blocks block
    let r := L.events (inputOracle L.inputs) (worker j b k)
    let p := point j b k 0
    let q := point j b k 1
    r.2 = true ∧ writesOf r.1 = writesOf (changes p q (v p) (v q)) := by
  have hp := point_lt hb hk (show 0 < 2 by decide)
  have hq := point_lt hb hk (show 1 < 2 by decide)
  have small : 2^(d+j+1) ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) h.bound
  exact finish (L := launch kernel d j u tw out blocks block)
    (buffer_sizes _ _ _ _ _) rfl sz rfl (pre := prepare) rfl hp hq small
    (h.finite _ hp) (h.finite _ hq) (h.prepare_runs hb hk pos fits)

#print axioms Stage.thread

end Library.Numerics.Fourier.Fft.Radix
