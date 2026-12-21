module

public import DirectX86.InWord

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {α β γ : Type} {space : AddressSpace} {s : WpEnv} {x : InstrState}
    {p : Prog α} {q : Prog β} {a : Option α} {b : Option β}

def ReadOnly (space : AddressSpace) (r : Req) (replies : r.Ans → Bool → Prop) : Prop :=
  ∀ (s : WpEnv) (x : InstrState), s.space = space → Plain x.saved.user →
    Req.Modelled space x.saved r ∧ ∀ Q, (∀ ans d, replies ans d →
      Q ans (if d then { x with delayed := true } else x)) →
        ReqWp s.config space s.footprint x r Q

inductive Resolves (space : AddressSpace) : Prog α → Option α → Prop
  | ret (v : α) : Resolves space (.ret v) (some v)
  | fault {la : U64} {acc : Access} {cause} (hit : (space.lookup acc.kind la.toNat).isSome) :
    Resolves space (.exit (.raise (.pageFault la acc cause))) none
  | ask {r : Req} {k : r.Ans → Prog α} {replies : r.Ans → Bool → Prop} {v}
      (allowed : ReadOnly space r replies)
      (next : ∀ ans d, replies ans d → Resolves space (k ans) (if d then none else v)) :
    Resolves space (.ask r k) v

namespace Resolves

theorem wp {Q} (h : Resolves s.space p a) (plain : Plain x.saved.user) (rs : s.Restarts x)
    (delayed : a = none → x.delayed = true) (k : ∀ v, a = some v → Q v x) : s.Wp p x Q := by
  induction h generalizing x with
  | ret => exact k _ rfl
  | fault hit =>
    have eq : { x with delayed := true } = x := by cases x; simp_all
    exact eq ▸ rs _ _ _ hit
  | ask ok _ ih =>
    obtain ⟨model,rule⟩ := ok s x rfl plain
    refine ⟨model, rule _ fun ans d hd => ?_⟩
    cases d
    · exact ih ans false hd plain rs delayed k
    · exact ih ans true hd plain (fun _ _ _ => rs _ _ _) (fun _ => rfl) (by simp)

theorem seq {g : α → Prog β} (h : Resolves space p a)
    (stop : a = none → b = none) (more : ∀ v, a = some v → Resolves space (g v) b) :
    Resolves space (p >>= g) b := by
  induction h generalizing b with
  | ret => exact more _ rfl
  | fault hit => rw [stop rfl]; exact .fault hit
  | ask ok _ ih =>
    refine .ask ok fun ans d hd => ?_
    cases d
    · exact ih ans false hd stop more
    · exact ih ans true hd (fun _ => rfl) (by simp)

theorem bind {v : α} {g : α → Prog β} (h : Resolves space p (some v))
    (more : Resolves space (g v) b) : Resolves space (p >>= g) b :=
  h.seq (by simp) (by rintro _ h; cases h; exact more)

theorem either {g : Bool → Prog α} (k : ∀ u, Resolves space (g u) a) :
    Resolves space (Prog.anyBool >>= g) a := by
  refine .ask (replies := fun _ d => d = false) ?_ ?_
  · exact fun _ _ _ _ => ⟨trivial, fun _ h v _ => h v false rfl⟩
  · rintro n d rfl
    exact k (n != 0)

theorem choice {d : Choice} {g : Bool → Prog α} (k : ∀ u, Resolves space (g u) a) :
    Resolves space (Prog.shows d >>= g) a := by
  refine .ask (replies := fun _ d => d = false) ?_ ?_
  · exact fun _ _ _ _ => ⟨trivial, fun _ h v _ => h v false rfl⟩
  · rintro v d rfl
    exact k v

theorem translate {la : U64} {kind addr} (low : la.toNat < 2 ^ 47)
    (found : space.lookup kind la.toNat = some addr) :
    Resolves space (Physical.translate la ⟨kind, .user, .b64⟩) (some addr) := by
  have shadow : Access.isShadow ⟨kind, .user, .b64⟩ = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  rw [Physical.translate, wrap64]
  refine .ask (replies := fun a d => (a = Translation.ok addr ∧ d = false) ∨
    (∃ c, a = Translation.pageFault c ∧ d = true)) ?_ ?_
  · intro _ _ _ plain
    constructor
    · simp [Req.Modelled, shadow, plain.keys, canonical_low low, Access.isUser]
    · intro Q h
      refine ⟨?_,fun cause => h _ true (.inr ⟨cause,rfl,rfl⟩),
        fun _ beyond => nomatch found.symm.trans beyond.refused⟩
      rw [AddressSpace.translate, found]
      exact h _ false (.inl ⟨rfl,rfl⟩)
  · rintro _ _ (⟨rfl,rfl⟩|⟨c,rfl,rfl⟩)
    · exact .ret _
    · exact .fault (by simp [found])

end Resolves

end LeanExe.X86.Memory
