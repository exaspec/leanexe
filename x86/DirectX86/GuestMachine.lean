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

def viewAfter (x : Machine) (r : Regs) (y : InstrState) : Machine :=
  ⟨intRegs r.user,{x.v with mem := y.mem},simd r.user⟩

def Counted (r u : Regs) :=
  u.rip = r.rip ∧ (u.gpr.get .rcx).toNat < (r.gpr.get .rcx).toNat

def Progress (X : Setting) (r u : Regs) :=
  Ordinary X.config u ∧ PrivilegedUnchanged r u ∧ Counted r u

def Stalled (r u : Regs) :=
  r.systemFlags.rf = false ∧ u = {r with systemFlags.rf := true}

def Resumes (X : Setting) (x : Machine) (ready post : Machine → Prop) (r : Regs) (y : InstrState) :=
  (y.saved = r ∧ ready (viewAfter x y.saved y)) ∨
    (Progress X r y.saved ∧ post (viewAfter x y.saved y))

def Restorable (s : WpEnv) (X : Setting) (x : Machine) (ready post : Machine → Prop) (r : Regs) :=
  ∀ y, Resumes X x ready post r y → s.Restarts y

def After (X : Setting) (x : Machine) (ready post : Machine → Prop) (r u : Regs) (y : InstrState) :=
  (y.saved = r ∨ Progress X r y.saved) ∧ Ordinary X.config u ∧ PrivilegedUnchanged y.saved u ∧
    (((u.systemFlags.rf = false ∨ Counted r u) ∧ post (viewAfter x u y)) ∨
      (Stalled r u ∧ ready (viewAfter x u y)))

def Attempt (X : Setting) (x : Machine) (ready post : Machine → Prop) : Prop :=
  ∃ bytes i next,
    Fetches (fun _ _ _ => true) X.config X.footprint x.a x.v bytes i next ∧
    ∀ onFault j r,
      let s : WpEnv := ⟨X.config,x.v.kernel.space,X.footprint,onFault,⟨X.config.cfg.cpu j,r⟩⟩
      Ordinary X.config r → agrees x.a x.f r.user →
      s.Restarts ⟨r,x.v.mem,false⟩ → Restorable s X x ready post r →
      s.Runs i.dispatch {r with user := fetched r.user bytes.length} ⟨r,x.v.mem,false⟩
        fun _ => After X x ready post r

def Instruction (X : Setting) (x : Machine) (post : Machine → Prop) : Prop :=
  ∃ ready, ready x ∧ ∀ z, ready z → Attempt X z ready post

section
variable {X : Setting} {x : Machine} {s : WpEnv} {p q : Machine → Prop} {r u : Regs} {z : InstrState}

theorem Instruction.single {bytes i next}
    (fetch : Fetches (fun _ _ _ => true) X.config X.footprint x.a x.v bytes i next)
    (run :
    ∀ onFault j saved,
      let s : WpEnv := ⟨X.config, x.v.kernel.space, X.footprint, onFault,
        ⟨X.config.cfg.cpu j, saved⟩⟩
      Ordinary X.config saved → agrees x.a x.f saved.user →
      s.Restarts ⟨saved, x.v.mem, false⟩ →
      ∀ r, Ordinary X.config r → agrees { x.a with rip := next } x.f r.user →
      s.Runs i.dispatch r ⟨saved, x.v.mem, false⟩ fun _ r' y =>
        y.saved = saved ∧ ∃ b f, r' = update r b f ∧ p ⟨b, { x.v with mem := y.mem }, f⟩) :
    Instruction X x p := by
  refine ⟨(· = x),rfl,?_⟩
  intro z h
  subst z
  refine ⟨_,_,_,fetch,?_⟩
  intro onFault j r env o same restart _
  obtain ⟨a,f,v⟩ := x
  obtain ⟨regs,vec⟩ := same
  dsimp only at regs vec
  subst a v
  cases fetch.next
  refine (run _ _ r o ⟨rfl,rfl⟩ restart _ (o.fetched _) ⟨rfl,rfl⟩).mono ?_
  rintro _ _ y ⟨saved,b,g,rfl,post⟩
  rw [After,saved]
  exact ⟨.inl rfl,⟨{o.user with},o.system,o.hidden⟩,
    ⟨rfl,⟨o.hidden,.same _⟩,⟨rfl,rfl,o.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,.inl ⟨.inl rfl,post⟩⟩

variable {ready : Machine → Prop}

theorem Resumes.mono (h : Resumes X x ready p r z) (k : ∀ y, p y → q y) :
    Resumes X x ready q r z :=
  h.imp_right fun a => ⟨a.1,k _ a.2⟩

theorem Restorable.weaken (h : Restorable s X x ready q r) (k : ∀ y, p y → q y) :
    Restorable s X x ready p r := fun y a => h y (a.mono k)

theorem After.mono (h : After X x ready p r u z) (k : ∀ y, p y → q y) :
    After X x ready q r u z :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.imp_left fun a => ⟨a.1,k _ a.2⟩⟩

theorem Instruction.mono (act : Instruction X x p) (k : ∀ y, p y → q y) :
    Instruction X x q := by
  obtain ⟨again,initial,step⟩ := act
  refine ⟨again,initial,fun z hz => ?_⟩
  obtain ⟨bs,i,next,fetch,run⟩ := step z hz
  exact ⟨bs,i,next,fetch,fun o j g now same rs restart =>
    (run o j g now same rs (restart.weaken k)).mono fun _ _ _ after => after.mono k⟩

end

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
  refine .single fetch ?_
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
