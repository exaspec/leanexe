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
  obtain ⟨evs,l,ran,empty,hr,result⟩ := h.prepare_runs hb hk pos fits []
  have endRun := stores (o := inputOracle (buffers (2^(d+j+1)) d j u tw))
    (s := threadShape (sizes (2^(d+j+1))) (2 * 2^(d+j+1)) block (worker j b k))
    result hr (h.finite _ hp) (h.finite _ hq) rfl rfl hp hq small evs
  dsimp only [launch, Launch.events, Module.invoke]
  rw [buffer_sizes, sz]
  simp only [show (sizes (2^(d+j+1))).length = kernel.inputs from rfl, ↓reduceIte,
    show kernel.body = prepare ++ savePair from rfl, Stmt.execList_append, ran, List.nil_append,
    Res.andThen, endRun, writesOf_append, empty]
  exact ⟨rfl,trivial⟩

#print axioms Stage.thread

end Library.Numerics.Fourier.Fft.Radix
