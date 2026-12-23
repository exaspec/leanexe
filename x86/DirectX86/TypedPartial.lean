module

public import DirectX86.TypedDepth
public import DirectX86.ControlRepeat

/-! A successful source execution supplies the iteration bound. Each
fragment restores a typed stack and gives an actual machine path. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

structure Fragment (m : Module) (im : Native.Image) (entry arity n : Nat)
    (body : List UInt8) (ps : List ValueType) (off : Nat) (ts : List ValueType) (p : Program) where
  last : Nat
  out : List ValueType
  floor : Nat
  need : Program
  packed : Flat.Uniform p
  run : ∀ {e pos lim}, Ready m im e pos need lim →
    ∀ {ws vs}, Fits ws ps.length ts vs →
    ∀ {α : Type} {fuel : Nat} {st : Store α} {host : HostEnv α}, lim.allows fuel →
      exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel →
      ∃ us ys, Fits us ps.length out ys ∧ Holds floor vs ys ∧
        exec fuel m st (state ps ws vs) p host = .Fallthrough st (state ps us ys) ∧
        SegmentRun m im e pos entry arity ps.length n body last off need ws us lim

variable {m : Module} {im : Native.Image} {entry arity n off : Nat}
    {body : List UInt8} {ps ts : List ValueType} {p q : Program}

def Fragment.ofPlan (s : Plan (Copy.window arity body ps.length) ps n off ts p) :
    Fragment m im entry arity n body ps off ts p :=
  ⟨s.last, s.out, s.floor, [], s.packed, by
    intro e pos lim _ ws vs fit α fuel st host _ ends
    obtain ⟨us, ys, result, keep, executes, path⟩ := s.proof fit
    refine ⟨_, _, result, keep, ?_, ?_⟩
    · specialize executes fuel m st host []
      rw [List.append_nil, exec] at executes
      rw [← exec_fuel_mono (show fuel ≤ fuel+s.depth+1 by omega) ends]
      exact executes
    · intro X a b v w base bp low ptr balance start text ct _ _ active
      exact active.chunk ct path⟩

def Fragment.call {idx : Nat} {ds : List ValueType} {t : ValueType}
    (child : DirectTarget m im idx)
    (result : child.fn.results = [t])
    (room : ps.length+ds.length+max child.fn.numParams 1 ≤ n)
    (site : siteOK (Copy.window arity body ps.length) (entry+38) off child.target
      (ps.length+ds.length) (entry+exitAt arity body) = true) :
    Fragment m im entry arity n body ps off (child.fn.params.reverse ++ ds) [.call idx] :=
  ⟨off+24, t :: ds, ds.length, [.call idx], Flat.cons (Flat.call idx) Flat.empty, by
    intro e pos lim children ws vs fit α fuel st host limit ends
    obtain ⟨j, rfl, fn, lookup, target, dest⟩ := child
    obtain ⟨rest, rfl, tail⟩ := fit.arguments
    cases fuel with
    | zero => exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      obtain ⟨live, down⟩ := Depth.descend limit
      obtain ⟨v, enc, run, step⟩ :=
        children j fn (by simp) lookup live target t dest result ws ps ds rest down ends
      refine ⟨_, _, tail.push enc, Holds.push tail.length.ge (Holds.remove _ tail.length.ge), step, ?_⟩
      intro X a b x w base bp low ptr balance start text ct bound reserve active
      exact active.invokeWith ct bound reserve live (by simp)
        ⟨j, rfl, fn, lookup, target, dest⟩ room site run⟩

def Fragment.append (a : Fragment m im entry arity n body ps off ts p)
    (b : Fragment m im entry arity n body ps a.last a.out q) :
    Fragment m im entry arity n body ps off ts (p ++ q) :=
  ⟨b.last, b.out, min a.floor b.floor, a.need ++ b.need, Flat.append a.packed b.packed, by
    intro e pos lim children ws vs fit α fuel st host limit ends
    rw [exec_append] at ends
    have good : exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨us, ys, mid, hl, left, first⟩ :=
      a.run (e := e) (pos := pos) (lim := lim) (fun j f h => children j f (List.mem_append_left _ h)) fit limit good
    rw [left] at ends
    have more : exec fuel m st (state ps us ys) q host ≠ .OutOfFuel := ends
    obtain ⟨xs, zs, out, hr, right, second⟩ :=
      b.run (e := e) (pos := pos) (lim := lim) (fun j f h => children j f (List.mem_append_right _ h)) mid limit more
    refine ⟨xs, zs, out, hl.trans hr, ?_, ?_⟩
    · rw [exec_append, left]
      exact right
    · intro X a b x w base bp low ptr balance start text ct bound reserve active
      obtain ⟨r, cover, backed⟩ := reserve
      refine (first ct bound ⟨r, fun i h => cover i (List.mem_append_left _ h), backed⟩ active).bind ?_
      exact fun _ _ next => second ct bound
        ⟨r, fun i h => cover i (List.mem_append_right _ h), backed⟩ next⟩

#print axioms Fragment.call
#print axioms Fragment.append

end LeanExe.X86.Native.Typed
