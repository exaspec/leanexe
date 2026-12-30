module

public import LeanExe.Optimization.Invariant

@[expose] public section

/-! Closed unsigned ranges for Wasm i64 values. Endpoints are naturals so
the analysis can detect wraparound before choosing a bound. Division and
remainder facts apply only on successful fallthrough. -/

namespace LeanExe.Optimization.Interval

structure Range where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def top : Range := ⟨0, 2^64 - 1⟩
def point (x : UInt64) : Range := ⟨x.toNat, x.toNat⟩
def word : Range := ⟨0, 2^32 - 1⟩

def Contains (r : Range) (x : UInt64) : Prop := r.lo ≤ x.toNat ∧ x.toNat ≤ r.hi

theorem full (x : UInt64) : Contains top x := by
  have := x.toNat_lt
  unfold Contains top
  dsimp
  omega

theorem exactValue (x : UInt64) : Contains (point x) x := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem extended (x : UInt32) : Contains word (UInt64.ofNat x.toNat) := by
  have hx := x.toNat_lt
  unfold Contains word
  rw [UInt64.toNat_ofNat_of_lt' (by change x.toNat < 2^64; omega)]
  dsimp
  omega

def bounded (l h : Nat) : Range := if h < 2^64 then ⟨l,h⟩ else top

def plus (a b : Range) := bounded (a.lo + b.lo) (a.hi + b.hi)
def times (a b : Range) := bounded (a.lo * b.lo) (a.hi * b.hi)
def minus (a b : Range) : Range :=
  if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩ else top

def mask (a b : Range) : Range := ⟨0, min a.hi b.hi⟩
def quotient (a b : Range) : Range := ⟨a.lo / b.hi, a.hi / max 1 b.lo⟩
def residue (a b : Range) : Range := ⟨0, min a.hi (b.hi - 1)⟩

variable {a b : Range} {x y : UInt64}

private theorem within {l h z : Nat} (eq : x.toNat = z % 2^64) (lo : l ≤ z) (hi : z ≤ h) :
    Contains (bounded l h) x := by
  unfold bounded
  split
  · rename_i small
    unfold Contains
    rw [eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi small)]
    exact ⟨lo, hi⟩
  · exact full x

theorem add (u : Contains a x) (v : Contains b y) : Contains (plus a b) (x + y) :=
  within (UInt64.toNat_add _ _) (Nat.add_le_add u.1 v.1) (Nat.add_le_add u.2 v.2)

theorem mul (u : Contains a x) (v : Contains b y) : Contains (times a b) (x * y) :=
  within (UInt64.toNat_mul _ _) (Nat.mul_le_mul u.1 v.1) (Nat.mul_le_mul u.2 v.2)

theorem sub (u : Contains a x) (v : Contains b y) : Contains (minus a b) (x - y) := by
  unfold minus
  split
  · unfold Contains at *
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    dsimp
    omega
  · exact full (x - y)

theorem band (u : Contains a x) (v : Contains b y) : Contains (mask a b) (x &&& y) := by
  unfold Contains
  rw [UInt64.toNat_and]
  exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left u.2,
    Nat.le_trans Nat.and_le_right v.2⟩⟩

theorem div (u : Contains a x) (v : Contains b y) (nz : y ≠ 0) :
    Contains (quotient a b) (x / y) := by
  have pos : 0 < y.toNat := Nat.pos_of_ne_zero (fun e => nz (UInt64.toNat_inj.mp e))
  unfold Contains
  rw [UInt64.toNat_div]
  exact ⟨Nat.le_trans (Nat.div_le_div_right u.1) (Nat.div_le_div_left v.2 pos),
    Nat.le_trans (Nat.div_le_div_right u.2)
      (Nat.div_le_div_left (Nat.max_le.mpr ⟨pos, v.1⟩) (by omega))⟩

theorem rem (u : Contains a x) (v : Contains b y) (nz : y ≠ 0) :
    Contains (residue a b) (x % y) := by
  have below := Nat.mod_lt x.toNat (Nat.pos_of_ne_zero (fun e => nz (UInt64.toNat_inj.mp e)))
  unfold Contains
  rw [UInt64.toNat_mod]
  exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) u.2,
    Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le below v.2)⟩⟩

end LeanExe.Optimization.Interval
