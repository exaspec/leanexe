module

public import DirectX86.ControlRegion

/-! Recover structured regions directly from the input program. Every
successful decomposition carries its reconstruction equation, including
the argument order, branch depths and block types. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot

structure Split (p : Program) where
  main : Region
  rest : Program
  eq : p = main.program ++ rest

def Split.all {p : Program} (s : Split p) : { r : Region // p = r.program } :=
  ⟨.seq s.main (.plain s.rest), s.eq⟩

def linear (i : Instruction) := (Linear.parse i).isSome

structure Parts (p : Program) where
  first : Program
  rest : Program
  eq : p = first ++ rest

def parts (p : Program) : Parts p :=
  ⟨p.takeWhile linear, p.dropWhile linear, List.takeWhile_append_dropWhile.symm⟩

def runParts (p : Program) : Parts p :=
  let includeCall := fun i => match i with
    | Instruction.call _ => true
    | _ => linear i
  ⟨p.takeWhile includeCall, p.dropWhile includeCall, List.takeWhile_append_dropWhile.symm⟩

structure LoopParts (p : Program) where
  guardCode : Program
  update : Program
  eq : p = cycleBody guardCode update

def splitLoop (p : Program) : Option (LoopParts p) := do
  let ⟨g, rest, eq⟩ := runParts p
  match h : rest with
  | .geUI64 :: .br_if 1 :: tail =>
    match last : tail.reverse with
    | .br 0 :: u =>
      return ⟨g, u.reverse, by
        have endEq : tail = u.reverse ++ [.br 0] := by
          simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse last
        rw [eq, h, endEq]
        rfl⟩
    | _ => none
  | _ => none

/-- Depth bounds the search only. Exhaustion rejects the input. -/
def parse : Nat → (p : Program) → Option (Split p)
  | 0, _ => none
  | d+1, p => do
    let ⟨g, rest, eq⟩ := runParts p
    match h : rest with
    | [] => return ⟨.plain [], g, by rw [eq, h, List.append_nil]; rfl⟩
    | .geUI64 :: .iff 0 0 yes no [] [] :: tail =>
      let ⟨l, left⟩ := (← parse d yes).all
      let ⟨r, right⟩ := (← parse d no).all
      let ⟨t, q, suffix⟩ ← parse d tail
      return ⟨.seq (.branch g l r) t, q, by
        rw [eq, h, left, right, suffix]
        simp only [Region.program, choice, List.append_assoc, List.cons_append, List.nil_append]⟩
    | .block 0 0 [.loop 0 0 body [] []] [] [] :: tail =>
      let ⟨guardCode, update, dec⟩ ← splitLoop body
      let ⟨u, up⟩ := (← parse d update).all
      let ⟨t, q, suffix⟩ ← parse d tail
      return ⟨.seq (.plain g) (.seq (.iterate guardCode u) t), q, by
        rw [eq, h, dec, up, suffix]
        simp only [Region.program, whileLT, cycle, List.append_assoc, List.cons_append,
          List.nil_append]⟩
    | _ => none

#print axioms splitLoop
#print axioms parse

end LeanExe.X86.Native.Control
