module

public import DirectX86.TypedArgs
public import DirectX86.ControlBatch

/-! A typed chain composes checked intervals and native calls. Each
callee proof is supplied by an earlier round of the image checker. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def Provides (m : Module) (im : Native.Image) (e : Disk) (pos j : Nat) (fn : Function) : Prop :=
  ∀ target t, im.entries[m.imports.length+j]? = some target → fn.results = [t] →
    ∀ (ws : Words) (ps ts : List ValueType) (rest : List Value),
    let slot := ps.length+ts.length
    ∃ v d, Encodes t (bits v) v ∧ WindowRun m im e pos j fn target slot ws (bits v) .unlimited ∧
      ∀ {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α) (q : Program),
        exec (fuel+d+2) m st (state ps ws ((params fn.params (fromSlot ws slot)).reverse ++ rest))
          (.call (m.imports.length+j) :: q) host =
        exec (fuel+d+2) m st (state ps (put ws slot (bits v)) (v :: rest)) q host

def Children (m : Module) (im : Native.Image) (e : Disk) (pos : Nat) (p : Program) : Prop :=
  ∀ j fn, .call (m.imports.length+j) ∈ p → m.funcs[j]? = some fn →
    Provides m im e pos j fn

structure Chain (m : Module) (im : Native.Image) (entry arity n : Nat)
    (body : List UInt8) (ps : List ValueType) (off : Nat) (ts : List ValueType) (p : Program) where
  last : Nat
  out : List ValueType
  floor : Nat
  need : Program
  packed : Flat.Uniform p
  run : ∀ {e pos}, Children m im e pos need →
    ∀ {ws vs}, Fits ws ps.length ts vs →
      ∃ us ys d, Fits us ps.length out ys ∧ Holds floor vs ys ∧
        (∀ {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α) (q : Program),
          exec (fuel+d+1) m st (state ps ws vs) (p ++ q) host =
            exec (fuel+d+1) m st (state ps us ys) q host) ∧
        SegmentRun m im e pos entry arity ps.length n body last off need ws us

variable {m : Module} {im : Native.Image} {entry arity n off idx : Nat}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {t : ValueType}

def Chain.pure (s : Plan (Copy.window arity body ps.length) ps n off ts p) :
    Chain m im entry arity n body ps off ts p :=
  ⟨s.last, s.out, s.floor, [], s.packed, by
    intro e pos _ ws vs fit
    obtain ⟨us, ys, fit', keep, step, move⟩ := s.proof fit
    refine ⟨us, ys, s.depth, fit', keep, fun fuel st host q => step fuel m st host q, ?_⟩
    intro X a b v w base bp low ptr balance start text ct _ _ active
    exact active.chunk ct move⟩

theorem Holds.remove {d : Nat} {vs : List Value} (args : List Value)
    (len : d ≤ vs.length) : Holds d (args ++ vs) vs := by
  induction args with
  | nil => exact .refl
  | cons a args ih =>
    intro i bound
    have room : d ≤ (args ++ vs).length := by simp; omega
    exact (Holds.pop (v := a) room i bound).trans (ih i bound)

def Chain.call (child : DirectTarget m im idx)
    (result : child.fn.results = [t])
    (room : ps.length+ds.length+max child.fn.numParams 1 ≤ n)
    (site : siteOK (Copy.window arity body ps.length) (entry+38) off child.target
      (ps.length+ds.length) (entry+exitAt arity body) = true) :
    Chain m im entry arity n body ps off (child.fn.params.reverse ++ ds) [.call idx] :=
  ⟨off+24, t :: ds, ds.length, [.call idx], Flat.cons (Flat.call idx) Flat.empty, by
    intro e pos children ws vs fit
    obtain ⟨j, rfl, fn, lookup, target, dest⟩ := child
    obtain ⟨rest, rfl, tail⟩ := fit.arguments
    obtain ⟨v, d, enc, run, step⟩ :=
      children j fn (by simp) lookup target t dest result ws ps ds rest
    refine ⟨_, _, d+1, tail.push enc, Holds.push tail.length.ge (Holds.remove _ tail.length.ge), ?_, ?_⟩
    · intro α fuel st host q
      rw [← Nat.add_assoc fuel d 1]
      exact step fuel st host q
    · intro X a b x w base bp low ptr balance start text ct bound reserve active
      exact active.invokeWith ct bound reserve (by intro h; cases h) (by simp)
        ⟨j, rfl, fn, lookup, target, dest⟩ room site run⟩

def Chain.append (a : Chain m im entry arity n body ps off ts p)
    (b : Chain m im entry arity n body ps a.last a.out q) :
    Chain m im entry arity n body ps off ts (p ++ q) :=
  ⟨b.last, b.out, min a.floor b.floor, a.need ++ b.need, Flat.append a.packed b.packed, by
    intro e pos children ws vs fit
    obtain ⟨us, ys, d, mid, hl, left, first⟩ :=
      a.run (e := e) (pos := pos) (fun j f h => children j f (List.mem_append_left _ h)) fit
    obtain ⟨xs, zs, g, out, hr, right, second⟩ :=
      b.run (e := e) (pos := pos) (fun j f h => children j f (List.mem_append_right _ h)) mid
    refine ⟨xs, zs, d+g, out, hl.trans hr, ?_, ?_⟩
    · intro α fuel st host r
      rw [List.append_assoc, show fuel+(d+g) = fuel+g+d by omega, left,
        show fuel+g+d = fuel+d+g by omega, right]
    · intro X a b x w base bp low ptr balance start text ct bound reserve active
      obtain ⟨r, cover, backed⟩ := reserve
      refine (first ct bound ⟨r, fun i h => cover i (List.mem_append_left _ h), backed⟩ active).bind ?_
      exact fun _ _ next => second ct bound
        ⟨r, fun i h => cover i (List.mem_append_right _ h), backed⟩ next⟩

#print axioms Chain.call
#print axioms Chain.append

end LeanExe.X86.Native.Typed
