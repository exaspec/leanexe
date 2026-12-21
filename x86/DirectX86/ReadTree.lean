module

public import DirectX86.CrossPage

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {α β : Type} {s : WpEnv} {x : InstrState} {m : Contents} {p : Prog α} {P : α → Prop}
    {Q : β → Prop} {d e : Bool}

def ReadRequest (s : WpEnv) (m : Contents) (r : Req) (replies : r.Ans → Bool → Prop) : Prop :=
  ∀ x : InstrState, x.mem = m → Plain x.saved.user →
    Req.Modelled s.space x.saved r ∧ ∀ Q, (∀ ans b, replies ans b →
      Q ans (if b then {x with delayed := true} else x)) →
        ReqWp s.config s.space s.footprint x r Q

inductive Reads (s : WpEnv) (m : Contents) (P : α → Prop) : Bool → Prog α → Prop
  | done {d : Bool} {a : α} : P a → Reads s m P d (.ret a)
  | fault {la : U64} {acc : Access} {cause} (hit : (s.space.lookup acc.kind la.toNat).isSome) :
    Reads s m P true (.exit (.raise (.pageFault la acc cause)))
  | ask {d : Bool} {r : Req} {k : r.Ans → Prog α} {replies : r.Ans → Bool → Prop}
      (allowed : ReadRequest s m r replies)
      (next : ∀ ans b, replies ans b → Reads s m P (d || b) (k ans)) :
    Reads s m P d (.ask r k)

namespace Reads

theorem wp {post} (h : Reads s m P d p) (same : x.mem = m)
    (plain : Plain x.saved.user) (rs : s.Restarts x) (wait : d = true → x.delayed = true)
    (k : ∀ v (z : InstrState), P v → z.saved = x.saved → z.mem = x.mem → post v z) :
    s.Wp p x post := by
  induction h generalizing x with
  | done h => exact k _ x h rfl rfl
  | fault hit =>
    have eq : {x with delayed := true} = x := by cases x; simp_all
    exact eq ▸ rs _ _ _ hit
  | ask ok _ ih =>
    obtain ⟨model,rule⟩ := ok x same plain
    refine ⟨model, rule _ fun ans b hb => ?_⟩
    cases b
    · exact ih ans false hb same plain rs (by simpa using wait) k
    · exact ih ans true hb same plain (fun _ _ _ => rs _ _ _) (fun _ => rfl) k

theorem weaken (h : Reads s m P d p) (le : d ≤ e) : Reads s m P e p := by
  induction h generalizing e with
  | done now => exact .done now
  | fault hit => cases e <;> first | exact .fault hit | contradiction
  | @ask d _ _ _ ok _ ih =>
    refine .ask ok fun a b hb => ih a b hb ?_
    cases b <;> simp [le]

theorem mono {T : α → Prop} (h : Reads s m P d p) (k : ∀ a, P a → T a) :
    Reads s m T d p := by
  induction h with
  | done ha => exact .done (k _ ha)
  | fault hit => exact .fault hit
  | ask ok _ ih => exact .ask ok ih

theorem seq {g : α → Prog β} (h : Reads s m P d p)
    (more : ∀ v, P v → Reads s m Q d (g v)) :
    Reads s m Q d (p >>= g) := by
  induction h with
  | done ha => exact more _ ha
  | fault hit => exact .fault hit
  | ask ok _ ih =>
    refine .ask ok fun a b hb => ih a b hb fun v hv => (more v hv).weaken ?_
    cases b <;> simp

theorem bind {v : α} {g : α → Prog β} (h : Reads s m (· = v) d p)
    (more : Reads s m Q d (g v)) : Reads s m Q d (p >>= g) :=
  h.seq (by rintro _ rfl; exact more)

theorem either {g : Bool → Prog α} (k : ∀ u, Reads s m P d (g u)) :
    Reads s m P d (Prog.anyBool >>= g) := by
  refine .ask (replies := fun _ b => b = false) ?_ ?_
  · exact fun _ _ _ => ⟨trivial, fun _ more v _ => more v false rfl⟩
  · rintro n b rfl
    rw [Bool.or_false]
    exact k (n != 0)

theorem choice {c : Choice} {g : Bool → Prog α}
    (k : ∀ u, (s.config.cfg.profile c).admits u → Reads s m P d (g u)) :
    Reads s m P d (Prog.shows c >>= g) := by
  refine .ask (replies := fun u b => b = false ∧ (s.config.cfg.profile c).admits u) ?_ ?_
  · exact fun _ _ _ => ⟨trivial, fun _ more u hu => more u false ⟨rfl,hu⟩⟩
  · rintro u _ ⟨rfl,hu⟩
    rw [Bool.or_false]
    exact k u hu

theorem of_resolves {a} (h : Resolves s.space p a) (wait : a = none → d = true)
    (k : ∀ v, a = some v → P v) : Reads s m P d p := by
  induction h generalizing d with
  | ret v => exact .done (k _ rfl)
  | fault hit => rw [wait rfl]; exact .fault hit
  | ask ok _ ih =>
    refine .ask (fun x _ plain => ok s x rfl plain) fun ans b hb => ?_
    cases b
    · exact ih ans false hb (by simpa using wait) k
    · exact ih ans true hb (by simp) (by simp)

end Reads

#print axioms Reads.wp
#print axioms Reads.of_resolves

end LeanExe.X86.Memory
