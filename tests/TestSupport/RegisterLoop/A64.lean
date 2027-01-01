module

public import TestSupport.RegisterLoop.Source
public import LeanExe.A64.Image

@[expose] public section

/-! AArch64.  X0 holds the state, X1 the remaining count, and X2 and X3 the coefficients. -/

namespace RegisterLoop.Arm

open LeanExe.A64 Library.Random

def code : List Instr :=
  [.cbz 1 4, .madd 0 2 0 3, .subImm 1 1 1, .cbnz 1 524286, .ret 30]

def bytes : ByteArray := ⟨(imageBytes code).toArray⟩

def state (s : State) (pc x n : UInt64) : State :=
  { s with pc, regs := fun i => if i.val = 1 then n else if i.val = 0 then x else s.regs i }

def head (base n : UInt64) := if n = 0 then base + 16 else base + 4

def result (s : State) :=
  state s (s.regs 30) (repeatAffine (s.regs 0) (s.regs 1) (s.regs 2) (s.regs 3)) 0

variable {P : Platform} {read : UInt64 → Option UInt32} {s : State} {base : UInt64}

theorem start (h : CodeAt read s.pc code) :
    step P read s = some (state s (head s.pc (s.regs 1)) (s.regs 0) (s.regs 1)) := by
  have first : read s.pc = some (encode (.cbz 1 4)) := (CodeAt.cons.mp h).1
  rw [step_at first]
  have same : (fun i : Fin 31 => if i.val = 1 then s.regs 1 else
      if i.val = 0 then s.regs 0 else s.regs i) = s.regs := by
    funext i
    split
    · congr 1; omega
    split
    · congr 1; omega
    rfl
  unfold state
  rw [same]
  rfl

def update (s : State) (x : UInt64) := Lcg.affine (s.regs 2) (s.regs 3) x

private theorem replace (s : State) (x n : UInt64) :
    (fun i : Fin 31 => if i.val = 1 then n - 1 else if i.val = 0 then update s x else
      (state s 0 x n).regs i) = (state s 0 (update s x) (n - 1)).regs := by
  funext i
  simp [state]
  split <;> simp_all

theorem tick (h : CodeAt read base code) (s : State) (x n : UInt64) :
    run P read 3 (state s (base + 4) x n) =
      some (state s (head base (n - 1)) (update s x) (n - 1)) := by
  have branch : base + 12 + sext 19 524286 * 4 = base + 4 := by
    rw [UInt64.add_assoc]
    rfl
  have h1 : read (base + 4) = some (encode (.madd 0 2 0 3)) := h 1 (by decide)
  have h2 : read (base + 8) = some (encode (.subImm 1 1 1)) := h 2 (by decide)
  have h3 : read (base + 12) = some (encode (.cbnz 1 524286)) := h 3 (by decide)
  have one : step P read (state s (base + 4) x n) =
      some ((state s (base + 8) x n).setX 0 (update s x)) := by
    rw [step_at (i := .madd 0 2 0 3) h1]
    change some ((state s (base + 4 + 4) x n).setX 0 (s.regs 3 + s.regs 2 * x)) = _
    rw [UInt64.add_assoc, UInt64.add_comm (s.regs 3)]
    rfl
  have two : step P read ((state s (base + 8) x n).setX 0 (update s x)) =
      some (state s (base + 12) (update s x) (n - 1)) := by
    rw [step_at (i := .subImm 1 1 1) h2]
    change some {s with pc := base + 8 + 4, regs := fun i => if i.val = 1 then n - 1 else
      if i.val = 0 then update s x else (state s 0 x n).regs i} = _
    rw [UInt64.add_assoc, replace]
    rfl
  have three : step P read (state s (base + 12) (update s x) (n - 1)) =
      some (state s (head base (n - 1)) (update s x) (n - 1)) := by
    rw [step_at (i := .cbnz 1 524286) h3]
    change some (state s (if n - 1 ≠ 0 then base + 12 + sext 19 524286 * 4 else base + 12 + 4)
      (update s x) (n - 1)) = _
    rw [branch, UInt64.add_assoc, ite_not]
    rfl
  simp only [run, one, two, three, Option.bind_some]

private theorem concat (P : Platform) {t : State} {n : Nat} (k : Nat)
    (h : run P read n s = some t) : run P read (k + n) s = run P read k t := by
  induction n generalizing s with
  | zero =>
    simp only [run, Option.some.injEq] at h
    rw [h, Nat.add_zero]
  | succ n ih =>
    rw [run] at h
    rw [Nat.add_succ, run]
    cases hx : step P read s with
    | none => simp [hx] at h
    | some s' =>
      rw [hx, Option.bind_some] at h
      exact ih h

theorem iterations (P : Platform) (h : CodeAt read base code) (s : State) (x : UInt64)
    (n : Nat) (small : n < 2 ^ 64) :
    run P read (3 * n + 1) (state s (head base (UInt64.ofNat n)) x (UInt64.ofNat n)) =
      some (state s (s.regs 30) ((update s)^[n] x) 0) := by
  induction n generalizing x with
  | zero =>
    have ret : read (base + 16) = some (encode (.ret 30)) := h 4 (by decide)
    rw [Nat.mul_zero, Nat.zero_add, run, step_at (i := .ret 30) ret]
    rfl
  | succ n ih =>
    have nz : UInt64.ofNat (n + 1) ≠ 0 := by
      intro hz
      have eq := congrArg UInt64.toNat hz
      rw [UInt64.toNat_ofNat_of_lt' small] at eq
      simp at eq
    have pred : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
      rw [UInt64.ofNat_add]; exact UInt64.add_sub_cancel _ _
    rw [head, ite_eq_right nz, show 3 * (n + 1) + 1 = 3 * n + 1 + 3 by omega,
      concat P _ (tick h _ _ _), pred, Function.iterate_succ_apply]
    exact ih _ (by omega)

theorem run_exact (P : Platform) (h : CodeAt read s.pc code) :
    run P read (3 * (s.regs 1).toNat + 2) s = some (result s) := by
  rw [run, start h, Option.bind_some, result, iterate]
  have it := iterations P h s (s.regs 0) (s.regs 1).toNat (UInt64.toNat_lt _)
  rw [UInt64.ofNat_toNat] at it
  exact it

def Executes (file : ByteArray) : Prop :=
  file.size = 20 ∧ ∀ (P : Platform) (s : State),
    (∀ j (hj : j < file.size), s.mem (s.pc + UInt64.ofNat j) = file[j]) →
    run P (fetchFrom s.mem s.pc 5) (3 * (s.regs 1).toNat + 2) s = some (result s)

theorem verify {file : ByteArray} (eq : file = bytes) : Executes file := by
  subst file
  refine ⟨by decide +kernel, fun P s installed => run_exact P ?_⟩
  apply codeAt_fetchFrom (is := code) (by decide)
  intro j hj
  have sz : j < bytes.size := by simpa [bytes, ByteArray.size] using hj
  simpa [bytes, ByteArray.getElem_eq_getElem_data] using installed j sz

#print axioms verify

end RegisterLoop.Arm
