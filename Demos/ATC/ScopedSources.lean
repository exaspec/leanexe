module

public import Demos.ATC.CompositeScope
public import Demos.ATC.SourcesCases

@[expose] public section

namespace Demos.ATC.Sources

open Demos.ATC.Ledger Demos.ATC.Ledger.Words Wasm LeanExe.Pipeline
open Demos.ATC.Composite (Operation Inventory InScope)

variable {κ ν σ : Type}

def SourceInventory.obligations (inv : SourceInventory κ ν σ) : Inventory κ ν :=
  ⟨inv.entries.map Entry.key, inv.certified⟩

def SourceInventory.checked [DecidableEq κ] (inv : SourceInventory κ ν σ)
    (op : Operation) (k : κ) (members : List κ) (period : κ → Nat) : SourceInventory κ ν σ :=
  { inv with certified := (inv.obligations.checked op k members period).certified }

theorem scoped_iff [DecidableEq κ] [DecidableEq σ] (op : Operation) (k : κ)
    (members : List κ) (period : κ → Nat) (inv : SourceInventory κ ν σ)
    (rs : List (Report κ ν σ)) :
    SourcesMet (inv.checked op k members period) rs ↔
      InScope op k members period inv.obligations ∧ SourcesMet inv rs := by
  simp only [SourcesMet, SourceInventory.checked, Inventory.checked, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, InScope]
  exact ⟨fun ⟨⟨c, s⟩, t⟩ => ⟨s, c, t⟩, fun ⟨s, c, t⟩ => ⟨⟨c, s⟩, t⟩⟩

theorem scoped_calls [DecidableEq ν] [DecidableEq σ] (env : HostEnv Unit) (store : Store Unit)
    (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) (k : UInt64)
    (ext members : List UInt64) (complete : Bool) (period : UInt64 → Nat)
    (inv : SourceInventory UInt64 ν σ) :
    let C := Sources.run bind steps
    let L := labels bind (C.history bind)
    let rs := steps.filterMap Console.report?
    Steps compiled.module env store bind Storage.empty [] (C.history bind) ∧
    ((C.tables.call bind (proposeInput bind C k ext complete
        (inv.checked .grant k members period))).2 = 2 ↔
      (InScope .grant k members period inv.obligations ∧ SourcesMet inv rs) ∧
      ¬ Used L k ∧ complete = true ∧ ¬ Active bind L (bind k).runway ∧
      ∀ j, (bind j).runway = (bind k).runway → ¬ Open L j) ∧
    ((C.tables.call bind (reconcileInput bind C k
        (inv.checked .release k members period))).2 = 3 ↔
      (InScope .release k members period inv.obligations ∧ SourcesMet inv rs) ∧
      Outstanding L k) := by
  obtain ⟨h, rs, -, -, g, r⟩ := sourcesSeries ν σ env store bind steps
  dsimp only
  refine ⟨h, ?_, ?_⟩
  · rw [g, scoped_iff, rs]
  · rw [r, scoped_iff, rs]

namespace Cases

def optional : SourceInventory UInt64 Nat Nat := needs (grantKey 21) []

theorem no_designated_source :
    sourceChecks optional [] = [.unknown] ∧
    sourceChecks optional [⟨7, grantKey 21, .met⟩] = [.met] ∧
    sourceChecks optional [⟨7, grantKey 21, .met⟩, ⟨9, grantKey 21, .unknown⟩] =
      [.inconsistent] := by decide +kernel

def scopedReply (k : UInt64) (op : Operation) (members : List UInt64)
    (period : UInt64 → Nat) : UInt64 :=
  let o := { grantKey 21 with operation := op }
  let C := Sources.run bindE [Console.report ⟨7, o, .met⟩]
  (C.tables.call bindE (proposeInput bindE C k [] true
    ((needs o [7]).checked .grant k members period))).2

theorem stale_inventory :
    scopedReply 21 .grant [] (fun _ => 1) = 2 ∧
    scopedReply 21 .grant [] (fun _ => 2) ≠ 2 ∧
    scopedReply 21 .release [] (fun _ => 1) ≠ 2 ∧
    scopedReply 22 .grant [] (fun _ => 1) ≠ 2 ∧
    scopedReply 22 .grant [21] (fun v => if v = 21 then 1 else 2) = 2 ∧
    scopedReply 22 .grant [21] (fun v => if v = 21 then 2 else 1) ≠ 2 := by decide +kernel

end Cases

end Demos.ATC.Sources
