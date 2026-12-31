module

public import Library.Numerics.Fourier.Fft.Scatter
public import Library.Numerics.Fourier.Fft.Batch

@[expose] public section

namespace Library.Numerics.Fourier.Fft

namespace Partition

open LeanExe.Dialect

/-- Relate two loop states at each index, allowing the steps to depend on an invariant. -/
theorem loop_rel {α β : Type} {n : UInt64} {x : α} {y : β}
    {f : UInt64 → α → α} {g : UInt64 → β → β}
    (R : ℕ → α → β → Prop) (init : R 0 x y)
    (step : ∀ i < n.toNat, ∀ u v, R i u v →
      R (i+1) (f (UInt64.ofNat i) u) (g (UInt64.ofNat i) v)) :
    R n.toNat (LeanExe.loop n x f) (LeanExe.loop n y g) := by
  unfold LeanExe.loop
  suffices h : ∀ m, m ≤ n.toNat →
      R m (Nat.fold m (fun i _ s => f (UInt64.ofNat i) s) x)
        (Nat.fold m (fun i _ s => g (UInt64.ofNat i) s) y) from h _ le_rfl
  intro m
  induction m with
  | zero => intro _; simpa using init
  | succ m ih =>
    intro hm
    rw [Nat.fold_succ, Nat.fold_succ]
    exact step m hm _ _ (ih (by omega))

def aligned (n : UInt64) (x : Array Float × Array Float) : Prop :=
  x.1.size = (2 * n).toNat ∧ x.2.size = (2 * n).toNat

theorem stage_pair (tw : Array (Float × Float)) {m : ℕ} (hm : m < 62)
    (x : Array Float × Array Float) (hx : aligned (UInt64.ofNat (2 ^ m)) x) :
    let n := UInt64.ofNat (2 ^ m)
    let y := LeanExe.loop (UInt64.ofNat m) x fun s p => (stage tw n s p.1 p.2, p.1)
    let z := LeanExe.loop (UInt64.ofNat m) x fun s p => (stageInto tw n s p.1 p.2, p.1)
    y = z ∧ aligned n y := by
  have ht : (UInt64.ofNat m).toNat = m := toNat_ofNat_lt (by omega)
  apply loop_rel (fun _ u v => u = v ∧ aligned (UInt64.ofNat (2^m)) u) ⟨rfl, hx⟩
  rintro s hs u _ ⟨rfl, h1, h2⟩
  rw [stage_eq _ _ _ hm (by omega) h2, stageInto_eq _ _ _ _ _ h2]
  exact ⟨rfl, build_size _ _, h1⟩

@[inline] def process (step : Array (Float × Float) → UInt64 → UInt64 → Array Float →
      Array Float → Array Float)
    (tw : Array (Float × Float)) (count n m : UInt64) (out : Array Float)
    (load : UInt64 → Array Float → Array Float)
    (store : UInt64 → Array Float → Array Float → Array Float) : Array Float :=
  let st := LeanExe.loop count
    (out, LeanExe.build (2 * n) fun _ => 0.0, LeanExe.build (2 * n) fun _ => 0.0) fun c st =>
    let r := LeanExe.loop m (load c st.2.1, st.2.2) fun s p => (step tw n s p.1 p.2, p.1)
    (store c r.1 st.1, r.1, r.2)
  st.1

theorem process_eq (tw : Array (Float × Float)) (count : UInt64) {m : ℕ} (hm : m < 62)
    (out : Array Float) (load : UInt64 → Array Float → Array Float)
    (store : UInt64 → Array Float → Array Float → Array Float)
    (size : ∀ c (x : Array Float), x.size = (2 * UInt64.ofNat (2^m)).toNat →
      (load c x).size = (2 * UInt64.ofNat (2^m)).toNat) :
    process stage tw count (UInt64.ofNat (2^m)) (UInt64.ofNat m) out load store =
    process stageInto tw count (UInt64.ofNat (2^m)) (UInt64.ofNat m) out load store := by
  let n := UInt64.ofNat (2 ^ m)
  let R := fun (_ : ℕ) (u v : Array Float × Array Float × Array Float) => u = v ∧ aligned n u.2
  unfold process
  apply congrArg Prod.fst
  suffices h : ∀ u v, R count.toNat u v → u = v from
    h _ _ (loop_rel R ⟨rfl, build_size _ _, build_size _ _⟩ (by
      rintro c _ u _ ⟨rfl, h1, h2⟩
      dsimp only [R]
      obtain ⟨eq, ok⟩ := stage_pair tw hm (load (UInt64.ofNat c) u.2.1, u.2.2) ⟨size _ _ h1, h2⟩
      rw [← eq]
      exact ⟨rfl, ok⟩))
  exact fun _ _ h => h.1

#print axioms process_eq

end Partition

end Library.Numerics.Fourier.Fft
