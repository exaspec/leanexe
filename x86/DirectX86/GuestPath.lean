module

public import DirectX86.GuestSteps
public import DirectX86.HostReply
public import DirectX86.TotalCall

@[expose] public section

open X86 X86.User X86.User.Linux X86.Demo
namespace LeanExe.X86.Execution.SingleThread

set_option maxRecDepth 12000

variable {X : Setting} {a b c : Boundary} {post : Machine → Prop}
variable {α : Type} {m : Wasm.Module} {im : Native.Image} {h : Host α} {s : Site} {n : Nat}
    {xs : List (Request α)}

def Boundary.resume (a : Boundary) (x : Machine)
    (current : switchTo 0 x.v.kernel = x.v.kernel) : Boundary :=
  ⟨{a.regs with
    gpr := x.a.gpr, rip := x.a.rip, flags := x.a.flags,
    vec := x.f.vec, mxcsr := x.f.mxcsr}, x.v, {a.plain with}, current⟩

def Responds (m : Wasm.Module) (im : Native.Image) (X : Setting) (h : Host α) :=
  ∀ s r (a : Boundary) f, DispatchAt m im X s h r a.guest f →
    ∃ y, replied m im X s h a.guest (f.invoke r.store r.args) y ∧
      switchTo 0 y.v.kernel = y.v.kernel

theorem responds (pure : h.stateless m) (stable : h.stable X) : Responds m im X h := by
  intro site req a f atSite
  obtain ⟨y,answer,same,_⟩ := pure.reply stable _ _ _ _ atSite
  exact ⟨y,answer,by rw [same]; exact a.current⟩

inductive Path (m : Wasm.Module) (im : Native.Image) (X : Setting) (s : Site) (h : Host α)
    (n : Nat) :
    Boundary → List (Request α) → Boundary → Prop
  | done {a : Boundary} : Path m im X s h n a [] a
  | guest {a b c : Boundary} {xs : List (Request α)} : Retired X a b →
      Path m im X s h n b xs c → Path m im X s h n a xs c
  | host {a b c : Boundary} {xs : List (Request α)} {child : Site} {r f} :
      child.Within s n → DispatchAt m im X child h r a.guest f →
      replied m im X child h a.guest (f.invoke r.store r.args) b.guest →
      Path m im X s h n b xs c → Path m im X s h n a (r :: xs) c

theorem path (host : Responds m im X h)
    (run : Execution.Runs X (callbackAt m im X s h n) post xs a.guest) :
    ∃ b, Path m im X s h n a xs b ∧ post b.guest := by
  generalize eq : a.guest = x at run
  induction run generalizing a with
  | done done => exact ⟨_,.done,eq ▸ done⟩
  | compute step _ ih =>
    subst_vars
    obtain ⟨b,one,after⟩ := retire (a := a) 0 step
    obtain ⟨c,rest,ok⟩ := ih _ after (a := b) rfl
    exact ⟨c,.guest one rest,ok⟩
  | callback call _ ih =>
    subst_vars
    obtain ⟨site,f,bound,dispatch,_,next⟩ := call
    obtain ⟨y,hit,current⟩ := host site _ a f dispatch
    obtain ⟨c,rest,ok⟩ := ih y (next _ hit) (a := a.resume y current) rfl
    exact ⟨c,.host (b := a.resume y current) bound dispatch hit rest,ok⟩

#print axioms path
#print axioms responds

def Follows (m : Wasm.Module) (im : Native.Image) (X : Setting) (s : Site) (h : Host α)
    (n : Nat) (a : Boundary) (trace : Nat → List (Request α)) :=
  ∃ (state : Nat → Boundary) (index : Nat → Nat), state 0 = a ∧ index 0 = 0 ∧
    ∀ i, ∃ k b, index (i+1) = index i + k + 1 ∧ Retired X (state i) b ∧
      Path m im X s h n b (interval trace (index i) (k+1)) (state (i+1))

theorem follows {trace : Nat → List (Request α)} (host : Responds m im X h)
    (run : Continues X (callbackAt m im X s h n) a.guest trace) :
    Follows m im X s h n a trace := by
  obtain ⟨inv,now,next⟩ := run
  let B := { p : Nat × Boundary // inv p.1 p.2.guest }
  have advance (u : B) :
      ∃ v : B, ∃ k b, v.val.1 = u.val.1 + k + 1 ∧ Retired X u.val.2 b ∧
        Path m im X s h n b (interval trace u.val.1 (k+1)) v.val.2 := by
    obtain ⟨k,one⟩ := next _ _ u.property
    obtain ⟨b,step,rest⟩ := retire (a := u.val.2) 0 one
    obtain ⟨c,steps,here⟩ := path host rest
    exact ⟨⟨(_,c),here⟩,k,b,rfl,step,steps⟩
  let seq : Nat → B := Nat.rec ⟨(0,a),now⟩ fun _ u => (advance u).choose
  exact ⟨fun i => (seq i).val.2,fun i => (seq i).val.1,rfl,rfl,
    fun i => (advance (seq i)).choose_spec⟩

theorem silent {service : Request α → Machine → (Machine → Prop) → Prop}
    (run : Execution.Runs X service post [] a.guest) :
    ∃ b : Boundary, (quiet X).Reachable a.process b.process ∧
      b.view.kernel = a.view.kernel ∧ b.view.trace = a.view.trace ∧ post b.guest := by
  generalize eq : a.guest = x at run
  generalize empty : ([] : List (Request α)) = rs at run
  induction run generalizing a with
  | done done => exact ⟨_,.start,rfl,rfl,eq ▸ done⟩
  | callback => contradiction
  | compute step _ ih =>
    subst_vars
    obtain ⟨b,⟨k,l,_,before,commit⟩,after⟩ := retire (a := a) 0 step
    obtain ⟨c,rest,ker,log,ok⟩ := ih _ after (a := b) rfl rfl
    exact ⟨c,(before.step commit).trans rest,ker.trans k,log.trans l,ok⟩

#print axioms follows
#print axioms silent

variable {ys : List (Request α)}

theorem Path.append (front : Path m im X s h n a xs b) (back : Path m im X s h n b ys c) :
    Path m im X s h n a (xs ++ ys) c := by
  induction front with
  | done => exact back
  | guest step _ ih => exact .guest step (ih back)
  | host bound call reply _ ih => exact .host bound call reply (ih back)

theorem Path.cut (run : Path m im X s h n a (xs ++ ys) c) : ∃ b, Path m im X s h n a xs b := by
  generalize eq : xs ++ ys = rs at run
  induction run generalizing xs with
  | done =>
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨_,.done⟩
  | guest step _ ih =>
    obtain ⟨_,before⟩ := ih eq
    exact ⟨_,.guest step before⟩
  | host bound call reply _ ih =>
    cases xs with
    | nil => exact ⟨_,.done⟩
    | cons x xs =>
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      obtain ⟨_,before⟩ := ih rest
      exact ⟨_,.host bound call reply before⟩

private theorem split (trace : Nat → List (Request α)) (i k : Nat) :
    interval trace 0 (i+k) = interval trace 0 i ++ interval trace i k := by
  induction k with
  | zero => simp [interval]
  | succ k ih =>
    rw [← Nat.add_assoc,interval.snoc,ih,interval.snoc,Nat.zero_add,List.append_assoc]

theorem Follows.prefix {trace : Nat → List (Request α)}
    (run : Follows m im X s h n a trace) (count : Nat) :
    ∃ b, Path m im X s h n a (interval trace 0 count) b := by
  obtain ⟨state,index,first,zero,more⟩ := run
  have toIndex (i : Nat) : i ≤ index i ∧ Path m im X s h n a (interval trace 0 (index i)) (state i) := by
    induction i with
    | zero => rw [zero,first]; exact ⟨Nat.le_refl _,.done⟩
    | succ i ih =>
      obtain ⟨k,b,inc,cpu,rest⟩ := more i
      rw [inc,Nat.add_assoc,split]
      exact ⟨by omega,ih.2.append (.guest cpu rest)⟩
  obtain ⟨le,front⟩ := toIndex count
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,split] at front
  exact front.cut

#print axioms Follows.prefix

end LeanExe.X86.Execution.SingleThread

namespace LeanExe.X86.Execution
open SingleThread _root_.X86.Demo

theorem Behavior.steps {α : Type} {m : Wasm.Module} {im : Native.Image}
    {X : Setting} {s : Site} {h : Host α} {a : Boundary} {u : Source α} {i st args}
    (run : Behavior m im X s h a.guest u i st args) (host : Responds m im X h) :
    (∃ xs last out b, Prefix m im s.budget.toNat u xs last ∧ terminal last out ∧
      Path m im X s h s.budget.toNat a xs b ∧ matchesResult m im X s h a.guest last.config.store.wasm out b.guest) ∨
    (∃ xs store b, Stopped m im s.budget.toNat u xs store ∧ Path m im X s h s.budget.toNat a xs b ∧
      Returned m im X s h a.guest store 4 [] b.guest) ∨
    ∃ stream trace, Infinite m im s.budget.toNat u stream trace ∧ Follows m im X s h s.budget.toNat a trace := by
  cases run with
  | finite _ last _ _ native =>
    rcases native with ⟨fit,done⟩ | ⟨_,_,_,halt,stop⟩
    · obtain ⟨_,steps,hit⟩ := path host done
      exact .inl ⟨_,_,_,_,fit,last,steps,hit⟩
    · obtain ⟨_,steps,hit⟩ := path host stop
      exact .inr (.inl ⟨_,_,_,halt,steps,hit⟩)
  | infinite _ _ native =>
    rcases native with ⟨fit,more⟩ | ⟨_,_,halt,stop⟩
    · exact .inr (.inr ⟨_,_,fit,follows host more⟩)
    · obtain ⟨_,steps,hit⟩ := path host stop
      exact .inr (.inl ⟨_,_,_,halt,steps,hit⟩)

#print axioms Behavior.steps

end LeanExe.X86.Execution
