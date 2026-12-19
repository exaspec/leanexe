module

public import DirectX86.CommandCall
public import DirectX86.ImportCall

/-! Identify a list of call sites in the linked ELF and apply the
instruction-level transfer theorem at each one. -/

@[expose] public section

namespace LeanExe.X86.Command
open LeanExe.X86.Link

structure Site where
  off : Nat
  idx : Fin 3
  slot : Nat

def Site.bytes (s : Site) (e : Disk) (code : Nat) :=
  fileBytes (e.read (code+s.off) 16) 16

def checkSites (o e : Disk) (start : Nat) (sites : List Site) : Bool :=
  match interfaceAt o e start with
  | none => false
  | some (code, _) => sites.all fun s =>
    decide (s.off + 16 ≤ o.length 1) &&
      checkSite (s.bytes e code) s.off (22*s.idx.val) s.slot

def Calls (m : Wasm.Module) (o e : Disk) (start : Nat) (sites : List Site) : Prop :=
  ∃ code entry, interfaceAt o e start = some (code, entry) ∧
    ∀ s ∈ sites, s.off + 16 ≤ o.length 1 ∧
      SiteTransfers m s.idx.val s.off s.slot (s.bytes e code)
        (((fileBytes (e.read code 66) 66).drop (22*s.idx.val)).take 22)

theorem Delivers.calls {m : Wasm.Module} {o e : Disk} {start : Nat} {sites : List Site}
    (h : Delivers m o e start) (checked : checkSites o e start sites = true) :
    Calls m o e start sites := by
  obtain ⟨code, entry, here, run⟩ := h
  simp only [checkSites, here, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine ⟨code, entry, here, fun s mem => ⟨(checked s mem).1, ?_⟩⟩
  refine siteTransfers (checked s mem).2 ?_ (run s.idx)
  have := s.idx.isLt
  simp only [List.length_take, List.length_drop, fileBytes, List.length_map, List.length_range]
  omega

#print axioms Delivers.calls

end LeanExe.X86.Command
