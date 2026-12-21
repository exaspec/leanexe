module

public import DirectX86.Location

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {space : AddressSpace} {kind : AccessKind} {p : U64} {n i : Nat}
variable {s : WpEnv} {x : InstrState} {r : Regs}

theorem Resolves.retried {t : Prog (List Loc)} {ls : List Loc}
    (h : Resolves space t (some ls)) : Resolves space (Physical.retried t) (some ls) := by
  rw [Physical.retried]
  refine h.bind (choice fun u => ?_)
  cases u
  · exact .ret _
  · exact h

theorem Available.locate (h : Available space kind p n) (pos : 0 < n) (short : n ≤ 8) :
    Resolves space (Physical.locate p n ⟨kind,.user,.b64⟩) (some (space.loc kind p.toNat n)) := by
  rw [Physical.locate]
  split
  next same =>
    have := beq_iff_eq.mp same
    exact h.lines pos (by omega)
  next more =>
    have cut : 0 < pageBytes - p.toNat % pageBytes := by unfold pageBytes; omega
    have lt : pageBytes - p.toNat % pageBytes < n := by
      have := mt beq_iff_eq.mpr more
      omega
    rw [Nat.min_eq_right (Nat.le_of_lt lt)]
    generalize eq : pageBytes - p.toNat % pageBytes = i at cut lt ⊢
    have le := Nat.le_of_lt lt
    have left := (h.left le).inPage cut (by omega)
    have right := (h.right le).inPage (by omega)
      (by rw [h.add le]; unfold pageBytes at *; omega)
    have div : (n-i-1) / pageBytes = 0 := by unfold pageBytes; omega
    have rem : min pageBytes (n-i) = n-i := Nat.min_eq_right (by unfold pageBytes; omega)
    rw [div]
    simp only [show List.range (0+1) = [0] from rfl,
      List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero, rem]
    refine (left.parallel right).retried.bind ?_
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, h.add le, splitLoc le]
    exact .ret _

theorem locate {bytes Q}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind p.toNat bytes)
    (size : bytes.length = n) (pos : 0 < n) (short : n ≤ 8)
    (low : p.toNat + n ≤ 2^47)
    (k : Q (s.space.loc kind p.toNat n) r x) :
    s.Runs (Sem.locate .ds p n kind) r x Q := by
  have span : Span p n := ⟨low,pos⟩
  have h : Available s.space kind p n := by
    refine ⟨low, fun j lt => ?_⟩
    obtain ⟨a,found,_⟩ := held.at (k := j) (by omega)
    exact Option.isSome_of_eq_some found
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  refine .lift ((h.locate pos short).wp plain restarts (by simp) ?_)
  rintro _ eq
  cases eq
  exact k

#print axioms locate

end LeanExe.X86.Memory
