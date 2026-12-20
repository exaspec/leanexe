module

public import DirectX86.TypedComplete

/-! Check closure of the callee set and use source fuel to prove recursive calls. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

variable {lim : Depth}

theorem AtDepth.offers (h : AtDepth m im e pos i fn lim) (stack : im.verifyCall m i fn ≠ true) :
    Offers m im e pos i fn lim := by
  intro target t dest result ws ps ts rest slot start α fuel st host limit ends
  obtain ⟨off, u, entry, output, _, runAll⟩ := h
  rw [dest] at entry
  cases entry
  rw [result] at output
  cases output
  have done : run fuel m (m.imports.length+i) st
      ((params fn.params (fromSlot ws slot)).reverse ++ rest) host ≠ .OutOfFuel := by
    intro bad
    rw [exec, execOne.eq_def] at ends
    simp [start, state, bad] at ends
  obtain ⟨v, enc, actual, path⟩ := runAll limit done
  refine ⟨v, enc, path.window stack, ?_⟩
  rw [exec, execOne.eq_def]
  simp only [start, state, actual, params_keep (show ps.length ≤ slot from Nat.le_add_right _ _), exec]

def totalWord (fn : Function) : Bool :=
  decide (fn.params = List.replicate fn.numParams .i64 ∧ fn.results = [.i64])

def family (m : Module) (im : Native.Image) :=
  m.funcs.zipIdx.map fun (f, j) =>
    if im.verifyCall m j f then
      if totalWord f then some [] else none
    else if (loopBody m im j f).isSome then some (f.body ++ sites f) else none

def prune (m : Module) (table : List (Option Program)) (mask : List Bool) :=
  table.map fun p => p.any (dependencies m mask)

def eligibleFunctions (m : Module) (im : Native.Image) : List Bool :=
  let table := family m im
  (List.range m.funcs.length).foldl (fun prev _ => prune m table prev)
    (List.replicate m.funcs.length true)

/-- Membership is checked against a closed set. No completeness property
of the search procedure is needed to justify a recursive assumption. -/
def closed (m : Module) (im : Native.Image) (mask : List Bool) : Bool :=
  mask.zipIdx.all fun (keep, j) => !keep || (prune m (family m im) mask)[j]?.getD false

def recursiveCheck (m : Module) (im : Native.Image) (i : Nat) (fn : Function) : Bool :=
  let mask := eligibleFunctions m im
  closed m im mask && (loopBody m im i fn).isSome &&
    dependencies m mask (fn.body ++ sites fn)

theorem closed.entry {mask : List Bool} (ok : closed m im mask = true)
    (lookup : m.funcs[i]? = some fn) (member : mask[i]? = some true) :
    (im.verifyCall m i fn = true ∧ totalWord fn = true) ∨
      (im.verifyCall m i fn ≠ true ∧ (loopBody m im i fn).isSome = true ∧
        dependencies m mask (fn.body ++ sites fn) = true) := by
  have found := List.all_eq_true.mp ok (true, i) (List.mk_mem_zipIdx_iff_getElem?.mpr member)
  simp only [Bool.not_true, Bool.false_or, prune, family, List.getElem?_map,
    List.getElem?_zipIdx, lookup, Option.map_some, Option.getD_some, Nat.zero_add] at found
  split at found
  · rename_i yes
    split at found
    · exact .inl ⟨yes, by assumption⟩
    · contradiction
  · rename_i no
    split at found
    · exact .inr ⟨no, by assumption, found⟩
    · contradiction

theorem closed.ready {mask : List Bool} (ok : closed m im mask = true)
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (d : Nat) :
    ∀ p, dependencies m mask p = true → Ready m im e pos p (.limit d) := by
  induction d with
  | zero =>
    intro p _ j f _ _ live
    exact False.elim (live rfl)
  | succ d ih =>
    intro p deps j f mem lookup _
    have hit := List.all_eq_true.mp deps _ mem
    change mask[m.imports.length+j-m.imports.length]?.getD false = true at hit
    rw [Nat.add_sub_cancel_left] at hit
    have member : mask[j]? = some true := by
      cases eq : mask[j]? with
      | none => rw [eq] at hit; contradiction
      | some b => rw [eq] at hit; exact congrArg some hit
    rcases closed.entry ok lookup member with ⟨total, sig⟩ | ⟨no, found, next⟩
    · unfold totalWord at sig
      have types := of_decide_eq_true sig
      exact (providesWord lookup total (Native.Image.call image same lookup total)
        types.1 types.2).offers (.inr total)
    · exact ((Option.get _ found).atDepth image same lookup (ih _ next)).offers no

theorem recursiveCheck_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (ok : recursiveCheck m im i fn = true) (d : Nat) :
    AtDepth m im e pos i fn (.limit d) := by
  simp only [recursiveCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨valid, found⟩, deps⟩ := ok
  exact (Option.get _ found).atDepth image same lookup (closed.ready valid image same d _ deps)

#print axioms AtDepth.offers
#print axioms closed.entry
#print axioms closed.ready
#print axioms recursiveCheck_ok

end LeanExe.X86.Native.Typed
