module

public import DirectX86.ReadOrder
public import X86.Proofs.Monad

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {α β : Type} {s : WpEnv} {x : InstrState} {m : Contents} {p : Prog α} {P : α → Prop}
    {Q : β → Prop} {d : Bool}

namespace Reads

theorem catches {g : Sum Exception α → Prog β} (h : Reads s m P d p)
    (ok : ∀ v, P v → Reads s m Q d (g (.inr v)))
    (fail : ∀ la (acc : Access) cause, (s.space.lookup acc.kind (Bits.toNat la)).isSome →
      Reads s m Q true (g (.inl (.pageFault la acc cause)))) :
    Reads s m Q d (p.attempt >>= g) := by
  induction h with
  | done ha => rw [Prog.attempt]; exact ok _ ha
  | fault hit => rw [Prog.attempt]; exact fail _ _ _ hit
  | ask yes _ ih =>
    rw [Prog.attempt]
    refine .ask yes fun a b hb => ih a b hb fun v hv => (ok v hv).weaken ?_
    cases b <;> simp

theorem option (h : Reads s m P d p) :
    Reads s m (fun v => ∀ a, v = some a → P a) d p.toOption := by
  induction h with
  | done ha => rw [Prog.toOption]; exact .done (by intro a h; cases h; exact ha)
  | fault => rw [Prog.toOption]; exact .done (by simp)
  | ask ok _ ih => rw [Prog.toOption]; exact .ask ok ih

end Reads

def Observes (s : WpEnv) (m : Contents) (r : Regs) (P : α → Prop) (t : Sem α) :=
  Reads s m (fun a => P a.1 ∧ a.2 = r) false (t s.env r)

def detached (s : WpEnv) (r : Regs) (t : Sem α) := (t s.env r).bind fun a => Prog.ret a.1

namespace Observes

variable {r : Regs} {t : Sem α} {u : Sem β} {v : α}

theorem done (now : t s.env r = .ret (v,r)) (ok : P v) : Observes s m r P t := by
  rw [Observes, now]
  exact .done ⟨ok,rfl⟩

theorem pure (ok : P v) : Observes s m r P (pure v) := .done rfl ok

theorem seq {g : α → Sem β} (h : Observes s m r P t) (k : ∀ a, P a → Observes s m r Q (g a)) :
    Observes s m r Q (t >>= g) :=
  Reads.seq h (by rintro ⟨a,b⟩ ⟨pa,eq⟩; cases eq; exact k a pa)

theorem bind {g : α → Sem β} (h : Observes s m r (· = v) t) (k : Observes s m r Q (g v)) :
    Observes s m r Q (t >>= g) :=
  h.seq (by rintro _ rfl; exact k)

theorem lift (h : Reads s m P false p) : Observes s m r P (Sem.lift p) :=
  h.seq fun _ h => .done ⟨h,rfl⟩

theorem detach (h : Observes s m r P t) : Reads s m P false (detached s r t) :=
  Reads.seq h fun _ a => .done a.1

theorem runs {post} (h : Observes s m r P t) (same : x.mem = m) (plain : Plain x.saved.user)
    (restart : s.Restarts x)
    (k : ∀ v (z : InstrState), P v → z.saved = x.saved → z.mem = x.mem → post v r z) :
    s.Runs t r x post := by
  refine Reads.wp h same plain restart (by simp) ?_
  rintro ⟨v,b⟩ z ⟨hv,hb⟩ hs hm
  cases hb
  exact k v z hv hs hm

theorem shows (c : Choice) : Observes s m r (fun b => (s.config.cfg.profile c).admits b)
    (Sem.shows c) := by
  refine .lift (.ask (replies := fun u b => b = false ∧ (s.config.cfg.profile c).admits u) ?_ ?_)
  · exact fun _ _ _ => ⟨trivial, fun _ more u hu => more u false ⟨rfl,hu⟩⟩
  · rintro u _ ⟨rfl,hu⟩
    exact .done hu

theorem parallel {b : β} (h : Observes s m r (· = v) t) (i : Observes s m r (· = b) u) :
    Observes s m r (· = (v,b)) (Sem.par t u) := by
  change Observes s m r (· = (v,b)) (Sem.lift
    (Prog.par .accessesReorder (detached s r t) (detached s r u)))
  refine .lift ?_
  rw [Prog.par]
  refine .choice fun choose _ => ?_
  cases choose
  · exact h.detach.bind (i.detach.bind (.done rfl))
  · exact (h.detach.interleave i.detach).mono fun _ pair => Prod.ext pair.1 pair.2

theorem attempt {g : Sum Exception α → Sem β} (h : Observes s m r P t)
    (ok : ∀ a, P a → Observes s m r Q (g (.inr a)))
    (fail : ∀ la (acc : Access) cause, (s.space.lookup acc.kind (Bits.toNat la)).isSome →
      Reads s m (fun v => Q v.1 ∧ v.2 = r) true
        (g (.inl (.pageFault la acc cause)) s.env r)) :
    Observes s m r Q (Sem.attempt t >>= g) := by
  change Reads s m _ false (((detached s r t).attempt.bind fun a => .ret (a,r)).bind
    fun a => g a.1 s.env a.2)
  rw [Prog.bind_assoc]
  exact h.detach.catches ok fail

end Observes

#print axioms Observes.parallel
#print axioms Observes.attempt

end LeanExe.X86.Memory
