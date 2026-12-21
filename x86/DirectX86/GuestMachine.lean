module

public import DirectX86.SourceTrace
public import DirectX86.LoopPath

@[expose] public section

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo

namespace LeanExe.X86.Execution
open Dispatch

structure SIMD where
  vec : Table VReg (Bits 512)
  mxcsr : Mxcsr

def SIMD.standard (f : SIMD) : Prop :=
  { f.mxcsr with raised := Mxcsr.initial.raised } = Mxcsr.initial

def simd (u : UserRegs) : SIMD := ⟨u.vec, u.mxcsr⟩

structure Machine where
  a : IntRegs
  v : MachineView
  f : SIMD

def agrees (a : IntRegs) (f : SIMD) (u : UserRegs) : Prop :=
  intRegs u = a ∧ simd u = f

def update (r : Regs) (a : IntRegs) (f : SIMD) : Regs :=
  { withIntRegs r a with vec := f.vec, mxcsr := f.mxcsr }

def Instruction (X : Setting) (x : Machine) (post : Machine → Prop) : Prop :=
  ∃ bytes i next,
    Fetches (fun _ _ _ => true) X.config X.footprint x.a x.v bytes i next ∧
    ∀ onFault j saved,
      let s : WpEnv := ⟨X.config, x.v.kernel.space, X.footprint, onFault,
        ⟨X.config.cfg.cpu j, saved⟩⟩
      Ordinary X.config saved → agrees x.a x.f saved.user →
      s.Restarts ⟨saved, x.v.mem, false⟩ →
      ∀ r, Ordinary X.config r → agrees { x.a with rip := next } x.f r.user →
      s.Runs i.dispatch r ⟨saved, x.v.mem, false⟩ fun _ r' y =>
        y.saved = saved ∧ ∃ b f, r' = update r b f ∧ post ⟨b, { x.v with mem := y.mem }, f⟩

theorem Instruction.mono {X : Setting} {x : Machine} {p q : Machine → Prop}
    (act : Instruction X x p) (k : ∀ y, p y → q y) : Instruction X x q := by
  obtain ⟨bs, i, next, fetch, run⟩ := act
  refine ⟨bs, i, next, fetch, fun o j g now same restart r ok regs =>
    (run o j g now same restart r ok regs).mono ?_⟩
  rintro _ _ _ ⟨eq, b, f, rb, after⟩
  exact ⟨eq, b, f, rb, k _ after⟩

inductive Runs {α : Type} (X : Setting) (host : Request α → Machine → (Machine → Prop) → Prop)
    (post : Machine → Prop) : List (Request α) → Machine → Prop
  | done {x} : post x → Runs X host post [] x
  | compute {x xs p} : Instruction X x p →
      (∀ y, p y → Runs X host post xs y) → Runs X host post xs x
  | callback {x r xs p} : host r x p →
      (∀ y, p y → Runs X host post xs y) → Runs X host post (r :: xs) x

variable {α : Type} {X : Setting} {host : Request α → Machine → (Machine → Prop) → Prop}

theorem Runs.bind {x : Machine} {xs ys} {p q : Machine → Prop}
    (h : Runs X host p xs x) (k : ∀ y, p y → Runs X host q ys y) :
    Runs X host q (xs ++ ys) x := by
  induction h with
  | done now => exact k _ now
  | compute act _ ih => exact .compute act ih
  | callback act _ ih => exact .callback act ih

theorem first_of_reaches {a : IntRegs} {v : MachineView} {p : IntRegs → MachineView → Prop}
    {n : Nat} (h : Reaches X p (n+1) a v) (f : SIMD) :
    Instruction X ⟨a,v,f⟩ (fun y => Reaches X p n y.a y.v ∧ y.f = f) := by
  obtain ⟨bs, i, next, fetch, run⟩ := h
  refine ⟨bs, i, next, fetch, ?_⟩
  intro o j g s now _ restart r ok regs
  refine (run o s.env g now.user restart r ok regs.1).mono ?_
  rintro _ _ _ ⟨saved, b, rfl, later⟩
  exact ⟨saved, b, f, by rw [← show simd r.user = f from regs.2]; rfl, later, rfl⟩

theorem of_reaches {a : IntRegs} {v : MachineView} {p : IntRegs → MachineView → Prop}
    {n : Nat} (h : Reaches X p n a v) (f : SIMD) :
    Runs X host (fun y => p y.a y.v ∧ y.f = f) [] ⟨a, v, f⟩ := by
  induction n generalizing a v with
  | zero => exact .done ⟨h, rfl⟩
  | succ n ih =>
    refine .compute (first_of_reaches h f) ?_
    rintro ⟨b, w, g⟩ ⟨later, eq⟩
    change g = f at eq
    subst g
    exact ih later

theorem of_path {a : IntRegs} {v : MachineView} {p : IntRegs → MachineView → Prop}
    (h : Loop.Path X p a v) (f : SIMD) :
    Runs X host (fun y => p y.a y.v ∧ y.f = f) [] ⟨a, v, f⟩ := by
  induction h with
  | done now => exact .done ⟨now, rfl⟩
  | more run _ ih =>
    refine Runs.bind (ys := []) (of_reaches run f) ?_
    rintro ⟨b, w, g⟩ ⟨later, eq⟩
    change g = f at eq
    subst g
    exact ih _ _ later

#print axioms of_reaches
#print axioms of_path

end LeanExe.X86.Execution
