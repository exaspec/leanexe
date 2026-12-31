module

public import Library.Numerics.Fourier.Fft.Partition
public import Library.Numerics.Fourier.Fft.Workers

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Partition

open LeanExe.Dialect

def scatter (f : UInt64 → Float) (s b k : ℕ) (dst : Array Float) :=
  let put := fun (out : Array Float) (e c : ℕ) =>
    out.set! (slot s b k e c) (f (UInt64.ofNat (slot s b k e c)))
  put (put (put (put dst 0 0) 0 1) 1 0) 1 1

theorem scatter_get (f : UInt64 → Float) (dst : Array Float)
    {d s b k b' k' e c : ℕ} (hs : dst.size = 2 * 2 ^ (d + s + 1))
    (hb : b < 2 ^ d) (hk : k < 2 ^ s) (hk' : k' < 2 ^ s) (he : e < 2) (hc : c < 2) :
    (scatter f s b k dst)[slot s b' k' e c]! =
      if b' = b ∧ k' = k then f (UInt64.ofNat (slot s b' k' e c))
      else dst[slot s b' k' e c]! := by
  have lt : ∀ i < 2, ∀ j < 2, slot s b k i j < dst.size := fun i hi j hj =>
    hs.symm ▸ bounded hb hk hi hj
  have eq : ∀ i < 2, ∀ j < 2, slot s b' k' e c = slot s b k i j ↔
      b' = b ∧ k' = k ∧ e = i ∧ c = j := by
    intro i hi j hj
    exact ⟨disjoint hk' he hc hk hi hj, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  have h₀ : 0 < 2 := by decide
  have h₁ : 1 < 2 := by decide
  simp only [scatter]
  rw [get_set _ _ _ _ (by simpa using lt 1 h₁ 1 h₁),
    get_set _ _ _ _ (by simpa using lt 1 h₁ 0 h₀),
    get_set _ _ _ _ (by simpa using lt 0 h₀ 1 h₁),
    get_set _ _ _ _ (lt 0 h₀ 0 h₀)]
  simp only [eq 1 h₁ 1 h₁, eq 1 h₁ 0 h₀, eq 0 h₀ 1 h₁, eq 0 h₀ 0 h₀]
  by_cases h : b' = b ∧ k' = k
  · obtain ⟨rfl, rfl⟩ := h
    interval_cases e <;> interval_cases c <;> simp
  · simp [← and_assoc, h]

/-- The same array results from any ordering of the workers, provided each worker
reads the preceding stage and writes its four results. -/
theorem scheduled (f : UInt64 → Float) (dst : Array Float) (N L : UInt64)
    (step : UInt64 → Array Float → Array Float) {d s : ℕ}
    (hN : N.toNat = 2 ^ (d + s)) (hL : L.toNat = 2 * 2 ^ (d + s + 1))
    (hs : dst.size = L.toNat) (order : ℕ → ℕ)
    (bound : ∀ i < N.toNat, order i < N.toNat)
    (all : ∀ r < N.toNat, ∃ i < N.toNat, order i = r)
    (hstep : ∀ i < N.toNat, ∀ b < 2 ^ d, ∀ k < 2 ^ s, order i = worker s b k →
      ∀ out, step (UInt64.ofNat i) out = scatter f s b k out) :
    LeanExe.loop N dst step = LeanExe.build L f := by
  let P := fun (r : ℕ) (out : Array Float) =>
    out.size = L.toNat ∧ ∀ b < 2 ^ d, ∀ k < 2 ^ s, (∃ i < r, order i = worker s b k) →
      ∀ e < 2, ∀ c < 2, out[slot s b k e c]! = f (UInt64.ofNat (slot s b k e c))
  have init : P 0 dst := ⟨hs, by simp⟩
  have next : ∀ i out, i < N.toNat → P i out → P (i+1) (step (UInt64.ofNat i) out) := by
    intro i out hi h
    have hex : ∃ b < 2 ^ d, ∃ k < 2 ^ s, order i = worker s b k := by
      have hr := bound i hi
      rw [hN, pow_add] at hr
      exact ⟨order i / 2 ^ s, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hr,
        order i % 2 ^ s, Nat.mod_lt _ (by positivity), by rw [worker, mul_comm, Nat.div_add_mod]⟩
    obtain ⟨b, hb, k, hk, hbk⟩ := hex
    rw [hstep i hi b hb k hk hbk]
    refine ⟨by simp [scatter, h.1], ?_⟩
    rintro b' hb' k' hk' ⟨j, hj, hj'⟩ e he c hc
    rw [scatter_get f out (h.1.trans hL) hb hk hk' he hc]
    split
    · rfl
    · rename_i hne
      have hn : j ≠ i := fun hji =>
        hne (worker_unique hk hk' (hj'.symm.trans ((congrArg order hji).trans hbk)))
      exact h.2 b' hb' k' hk' ⟨j, by omega, hj'⟩ e he c hc
  obtain ⟨hout, hget⟩ := loop_induction (n := N) (f := step) P init next
  apply array_ext_get
  · rw [hout, build_size]
  · intro i hi
    rw [hout] at hi
    rw [build_get hi]
    rw [hL] at hi
    obtain ⟨b, hb, k, hk, e, he, c, hc, rfl⟩ := cover hi
    exact hget b hb k hk (all _ (hN.symm ▸ worker_lt hb hk)) e he c hc

theorem complete (f : UInt64 → Float) (dst : Array Float) (N L : UInt64)
    (step : UInt64 → Array Float → Array Float) {d s : ℕ}
    (hN : N.toNat = 2 ^ (d + s)) (hL : L.toNat = 2 * 2 ^ (d + s + 1))
    (hs : dst.size = L.toNat)
    (hstep : ∀ b < 2 ^ d, ∀ k < 2 ^ s, ∀ out : Array Float,
      step (UInt64.ofNat (worker s b k)) out = scatter f s b k out) :
    LeanExe.loop N dst step = LeanExe.build L f := by
  exact scheduled f dst N L step hN hL hs id (fun _ h => h) (fun i hi => ⟨i, hi, rfl⟩)
    (fun i _ b hb k hk eq => by rw [show i = worker s b k from eq]; exact hstep b hb k hk)

#print axioms scheduled
#print axioms complete

/-- The low bits of a worker index select the phase.  The remaining bits select the block. -/
theorem address {d s b k : ℕ} (hm : d + s + 1 < 62) (hb : b < 2 ^ d)
    (hk : k < 2 ^ s) :
    let i := UInt64.ofNat (worker s b k)
    let j := i &&& (UInt64.ofNat (2 ^ s) - 1)
    j = UInt64.ofNat k ∧ 2 * i - j = UInt64.ofNat (2 * b * 2 ^ s + k) := by
  have hr := worker_lt hb hk
  have h62 : 2 ^ (d + s) < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hs : 2 ^ s < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp : 0 < 2 ^ s := by positivity
  dsimp only
  have mask : UInt64.ofNat (worker s b k) &&& (UInt64.ofNat (2 ^ s) - 1) = UInt64.ofNat k := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, toNat_ofNat_lt (by omega), UInt64.toNat_one]
          omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), UInt64.toNat_one,
          Nat.and_two_pow_sub_one_eq_mod, worker, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hk, toNat_ofNat_lt (by omega)]
  refine ⟨mask, ?_⟩
  rw [mask]
  have prod : (2 * UInt64.ofNat (worker s b k)).toNat = 2 * worker s b k := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have off : 2 * b * 2 ^ s + k = 2 * worker s b k - k := by
    rw [worker, mul_assoc]
    omega
  have hkn : k ≤ worker s b k := Nat.le_add_left _ _
  apply UInt64.toNat.inj
  rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, prod, toNat_ofNat_lt (by omega)]
        omega), prod, toNat_ofNat_lt (by omega), off, toNat_ofNat_lt (by omega)]

theorem butterfly (tw : Array (Float × Float)) (cur out : Array Float)
    {d s b k : ℕ} (hm : d + s + 1 < 62) (hb : b < 2 ^ d) (hk : k < 2 ^ s) :
    let n := UInt64.ofNat (2 ^ (d + s + 1))
    let h := UInt64.ofNat (2 ^ s)
    let i := UInt64.ofNat (worker s b k)
    let j := i &&& (h - 1)
    let t := tw[(j * (n / (2 * h))).toNat]!
    write cur out (2 * i - j) h t.1 t.2 =
      scatter (entry tw n (UInt64.ofNat s) cur) s b k out := by
  obtain ⟨hk', hp⟩ := address hm hb hk
  obtain ⟨_, _, hdiv, ht, hx, hy, ha, hb'⟩ :=
    entry_indices d s b k 0 hm hk (by decide) (position hb hk (by decide))
  obtain ⟨h₀, h₁⟩ := coordinates tw cur hm hb hk (show 0 < 2 by decide)
  obtain ⟨h₂, h₃⟩ := coordinates tw cur hm hb hk (show 1 < 2 by decide)
  simp only [scatter, write]
  rw [hp, hk', hdiv, ht, ha, hb', hx, hy, h₀, h₁, h₂, h₃]
  simp only [slot, add_zero, ↓reduceIte, one_ne_zero]

#print axioms butterfly

theorem lengths {d s : ℕ} (hm : d + s + 1 < 62) :
    let n := UInt64.ofNat (2 ^ (d + s + 1))
    (n / 2).toNat = 2 ^ (d + s) ∧ (2 * n).toNat = 2 * 2 ^ (d + s + 1) := by
  have h62 : 2 ^ (d + s + 1) < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  dsimp only
  rw [UInt64.toNat_div, UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega), pow_succ, Nat.mul_div_cancel _ (by decide)]
  exact ⟨rfl, rfl⟩

theorem stage_eq (tw : Array (Float × Float)) (cur dst : Array Float)
    {m s : ℕ} (hm : m < 62) (hs : s < m)
    (hd : dst.size = (2 * UInt64.ofNat (2 ^ m)).toNat) :
    stage tw (UInt64.ofNat (2 ^ m)) (UInt64.ofNat s) cur dst =
      LeanExe.build (2 * UInt64.ofNat (2 ^ m))
        (entry tw (UInt64.ofNat (2 ^ m)) (UInt64.ofNat s) cur) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + s + 1 := ⟨m - s - 1, by omega⟩
  obtain ⟨hN, hL⟩ := lengths hm
  unfold stage
  rw [one_shiftLeft _ (by omega)]
  exact complete _ dst _ _ _ hN hL hd fun _ hb _ hk out => butterfly tw cur out hm hb hk

theorem stages (tw : Array (Float × Float)) (a z : Array Float)
    {m : ℕ} (hm : m < 62)
    (ha : a.size = (2 * UInt64.ofNat (2 ^ m)).toNat)
    (hz : z.size = (2 * UInt64.ofNat (2 ^ m)).toNat)
    (run : UInt64 → Array Float → Array Float → Array Float)
    (eq : ∀ s < m, ∀ cur dst : Array Float, dst.size = a.size →
      run (UInt64.ofNat s) cur dst =
        LeanExe.build (2 * UInt64.ofNat (2 ^ m))
          (entry tw (UInt64.ofNat (2 ^ m)) (UInt64.ofNat s) cur)) :
    (LeanExe.loop (UInt64.ofNat m) (a, z) fun s st => (run s st.1 st.2, st.1)).1 =
      bufs tw (UInt64.ofNat (2 ^ m)) a m := by
  let n := UInt64.ofNat (2 ^ m)
  let P := fun (k : ℕ) (st : Array Float × Array Float) =>
    st.1 = bufs tw n a k ∧ st.2.size = a.size
  have init : P 0 (a, z) := ⟨rfl, hz.trans ha.symm⟩
  have hnat := toNat_ofNat_lt (k := m) (by omega)
  have h := loop_induction (n := UInt64.ofNat m) (init := (a, z))
    (f := fun s st => (run s st.1 st.2, st.1)) P init (by
      intro k st hk ih
      exact ⟨by rw [eq k (by omega) _ _ ih.2, ih.1]; rfl,
        by rw [ih.1, bufs_size _ _ _ ha, ha]⟩)
  rw [hnat] at h
  exact h.1

theorem core_eq (inv half : Array UInt64) (xs : Array Float) {m : ℕ} (hm : m < 62) :
    coreWith inv half xs (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) =
      Fft.coreWith inv half xs (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) := by
  rw [coreWith_eq inv half xs m hm]
  exact stages _ _ _ hm (by rw [build_size]) (by rw [build_size]) _
    fun _ hs _ _ hd => stage_eq _ _ _ hm hs (hd.trans (build_size _ _))

#print axioms core_eq
#print axioms stage_eq
#print axioms stages

end Library.Numerics.Fourier.Fft.Partition
