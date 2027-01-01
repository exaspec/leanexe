module

public import TestSupport.FftDevice.Thread

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector Partition

theorem decode_worker {d j g : Nat} (hg : g < 2^(d+j)) :
    ∃ b < 2^d, ∃ k < 2^j, g = worker j b k := by
  rw [pow_add] at hg
  have hp : 0 < (2:Nat)^j := by positivity
  exact ⟨_, (Nat.div_lt_iff_lt_mul hp).mpr hg, _, Nat.mod_lt g hp, (Nat.div_add_mod' g _).symm⟩

def component (x : C) (c : Nat) := (if c = 0 then x.1 else x.2).toBits

private theorem either (P : Nat → Prop) : (∃ i < 2, P i) ↔ P 0 ∨ P 1 := by
  constructor
  · rintro ⟨i,hi,h⟩
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩

variable {d j b k block blocks : Nat} {u tw v : Nat → C} {out : Array UInt64}

def Workers (L : Launch) (d j : Nat) (v : Nat → C) : Prop :=
  ∀ b < 2^d, ∀ k < 2^j,
    Complete L (worker j b k) (point j b k 0) (point j b k 1)
      (v (point j b k 0)) (v (point j b k 1))

variable {L : Launch}

theorem Workers.writes (run : Workers L d j v) (hb : b < 2^d) (hk : k < 2^j)
    (i : Nat) (x : UInt64) :
    L.Writes (worker j b k) i x ↔
      ∃ e < 2, ∃ c < 2, i = slot j b k e c ∧ x = component (v (point j b k e)) c := by
  rw [Launch.writes_iff, (run b hb k hk).2]
  simp only [either]
  simp [changes, writesOf, Event.write?, slot, point, component, or_assoc]

theorem Workers.meets (run : Workers L d j v) (sz : L.output.size = 2 * 2^(d+j+1))
    (threads : L.threads = 2^(d+j)) : L.Meets (words (2^(d+j+1)) v) := by
  have split : ∀ g < L.threads, ∃ b < 2^d, ∃ k < 2^j, g = worker j b k :=
    fun _ hg => decode_worker (threads ▸ hg)
  apply L.meets_of_writes _ ((words_size _ _).trans sz.symm)
  · intro g hg
    obtain ⟨b,hb,k,hk,rfl⟩ := split _ hg
    exact (run b hb k hk).1
  · intro i hi
    obtain ⟨b,hb,k,hk,e,he,c,hc,rfl⟩ := cover (d := d) (s := j) (i := i) (hi.trans_eq sz)
    exact ⟨_, (worker_lt hb hk).trans_eq threads.symm, _, (run.writes hb hk _ _).mpr ⟨e,he,c,hc,rfl,rfl⟩⟩
  · intro g hg i x hit
    obtain ⟨b,hb,k,hk,rfl⟩ := split _ hg
    obtain ⟨e,he,c,hc,rfl,rfl⟩ := (run.writes hb hk _ _).mp hit
    have get := words_get v (point_lt hb hk he)
    rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
    · exact get.1
    · exact get.2
  · intro g g' hg hg' ne i x y hx hy
    obtain ⟨b,hb,k,hk,rfl⟩ := split _ hg
    obtain ⟨b',hb',k',hk',rfl⟩ := split _ hg'
    obtain ⟨e,he,c,hc,here,_⟩ := (run.writes hb hk _ _).mp hx
    obtain ⟨e',he',c',hc',there,_⟩ := (run.writes hb' hk' _ _).mp hy
    obtain ⟨rfl,rfl,_,_⟩ := disjoint hk he hc hk' he' hc' (here.symm.trans there)
    exact ne rfl

theorem Stage.writes (h : Stage d j u tw v) (hb : b < 2^d) (hk : k < 2^j)
    (pos : 0 < block) (fits : block < 2^32) (sz : out.size = 2 * 2^(d+j+1)) (i : Nat) (x : UInt64) :
    (launch kernel d j u tw out blocks block).Writes (worker j b k) i x ↔
      ∃ e < 2, ∃ c < 2, i = slot j b k e c ∧ x = component (v (point j b k e)) c := by
  have run : Workers (launch kernel d j u tw out blocks block) d j v :=
    fun _ h₁ _ h₂ => h.thread h₁ h₂ pos fits sz
  exact run.writes hb hk i x

theorem Stage.meets (h : Stage d j u tw v) (pos : 0 < block) (fits : block < 2^32)
    (sz : out.size = 2 * 2^(d+j+1)) (count : blocks * block = 2^(d+j)) :
    (launch kernel d j u tw out blocks block).Meets (words (2^(d+j+1)) v) := by
  have run : Workers (launch kernel d j u tw out blocks block) d j v :=
    fun _ hb _ hk => h.thread hb hk pos fits sz
  exact run.meets sz count

#print axioms Stage.meets

end Library.Numerics.Fourier.Fft.Radix
