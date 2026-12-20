module

public import DirectX86.TypedGraph

/-! Calls justified at smaller fuel. The depth is also the bound used
in the caller's reservation for recursive native frames. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def Offers (m : Module) (im : Native.Image) (e : Disk) (pos j : Nat) (fn : Function)
    (d : Depth) : Prop :=
  ∀ target t, im.entries[m.imports.length+j]? = some target → fn.results = [t] →
    ∀ (ws : Words) (ps ts : List ValueType) (rest : List Value),
    let slot := ps.length+ts.length
    let start := state ps ws ((params fn.params (fromSlot ws slot)).reverse ++ rest)
    ∀ {α : Type} {fuel : Nat} {st : Store α} {host : HostEnv α}, d.allows fuel →
      exec (fuel+1) m st start [.call (m.imports.length+j)] host ≠ .OutOfFuel →
      ∃ v, Encodes t (bits v) v ∧ WindowRun m im e pos j fn target slot ws (bits v) d ∧
        exec (fuel+1) m st start [.call (m.imports.length+j)] host =
          .Fallthrough st (state ps (put ws slot (bits v)) (v :: rest))

def Ready (m : Module) (im : Native.Image) (e : Disk) (pos : Nat) (p : Program) (d : Depth) : Prop :=
  ∀ j fn, .call (m.imports.length+j) ∈ p → m.funcs[j]? = some fn →
    d.live → Offers m im e pos j fn d.child

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function} {d : Depth}

theorem Provides.offers (h : Provides m im e pos i fn)
    (ok : d = .unlimited ∨ im.verifyCall m i fn = true) : Offers m im e pos i fn d := by
  intro target t dest result ws ps ts rest slot start α fuel st host _ ends
  obtain ⟨v, extra, enc, path, step⟩ := h target t dest result ws ps ts rest
  refine ⟨v, enc, ?_, ?_⟩
  · rcases ok with rfl | total
    · exact path
    · unfold WindowRun
      intro idx len size charge X a w bytes code base off start slots sp frame p balance
        low bottom delta saves scratch tmp q count args site prepared temp covers context
        below cover _ policy paid
      exact path site prepared temp covers context below cover (fun no => False.elim (no total)) policy paid
  · rw [← exec_fuel_mono (show fuel+1 ≤ fuel+extra+2 by omega) ends]
    have eval := step fuel st host []
    conv at eval => rhs; rw [exec]
    exact eval

theorem Children.ready {p : Program} (h : Children m im e pos p) :
    Ready m im e pos p .unlimited :=
  fun j f mem lookup _ => (h j f mem lookup).offers (.inl rfl)

#print axioms Provides.offers
#print axioms Children.ready

end LeanExe.X86.Native.Typed
