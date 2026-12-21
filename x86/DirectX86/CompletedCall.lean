module

public import DirectX86.Replay

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {h : Host α} {st t : Store α}
    {args : List Value} {xs : List (Request α)} {out : ObservableOutcome} {i n fuel : Nat}
    {s : Site} {x : Machine} {X : _root_.X86.Demo.Setting}

def Completes (m : Module) (im : Native.Image) (h : Host α) (i : Nat)
    (st : Store α) (args : List Value) (n : Nat) (xs : List (Request α))
    (t : Store α) (out : ObservableOutcome) : Prop :=
  ∃ a b, beginCall m im h.env i st args a ∧ Prefix m im n a xs b ∧
    terminal b out ∧ b.config.store.wasm = t

def replayCall (m : Module) (h : Host α) (i : Nat) (st : Store α)
    (args : List Value) (fuel : Nat) : Option (Record α) :=
  match initConfig ⟨m, h.env, #[]⟩ i st args.reverse with
  | .ok c => replay fuel c
  | .error _ => none

theorem replayCall.sound {r : Record α} (run : replayCall m h i st args fuel = some r)
    (bound : peak m im [allocate m im i] r.calls ≤ n) :
    Completes m im h i st args n r.requests r.store r.result := by
  unfold replayCall at run
  split at run
  · rename_i c init
    obtain ⟨last, path, ended, store⟩ := replay.sound run bound
    exact ⟨_, last, ⟨init, rfl⟩, path, ended, store⟩
  · contradiction

theorem Completes.reserved (done : Completes m im h i st args n xs t out)
    (room : n ≤ s.stackBytes) : Reserved m im s h.env i st args := by
  obtain ⟨a, _, entry, path, last, _⟩ := done
  intro b first ys c prefixRun
  cases entry.unique first
  obtain ⟨_, _, rest⟩ := path.remainder last prefixRun
  exact Nat.le_trans rest.initial room

theorem Completes.runs (done : Completes m im h i st args n xs t out)
    (all : Implements m im) (resolved : h.resolved m) (stable : h.stable X)
    (responsive : h.responsive m im X) (start : Start m im X s h i st args x)
    (atPC : ∃ off, im.entries[i]? = some off ∧ x.a.rip = Dispatch.pc s.code off)
    (enough : n ≤ s.budget.toNat) (room : n ≤ s.stackBytes) :
    Runs X (callbackAt m im X s h n) (matchesResult m im X s h x t out) xs x := by
  obtain ⟨_, entry, _, sim⟩ := all h X s x i st args resolved stable responsive start atPC
    (done.reserved room)
  obtain ⟨_, _, first, path, last, rfl⟩ := done
  cases entry.unique first
  exact sim.finishAt enough _ _ _ path last

#print axioms replayCall.sound
#print axioms Completes.runs

end LeanExe.X86.Execution
