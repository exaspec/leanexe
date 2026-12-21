module

public import DirectX86.Interleaved

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {space : AddressSpace} {kind : AccessKind} {p : U64} {n i : Nat}

theorem splitLoc {p : Nat} (le : i ≤ n) :
    space.loc kind p i ++ space.loc kind (p+i) (n-i) = space.loc kind p n := by
  unfold AddressSpace.loc
  rw [← List.filterMap_append]
  congr 1
  induction i generalizing p n with
  | zero => simp
  | succ i ih =>
    obtain _|n := n
    · omega
    rw [List.range'_succ, List.range'_succ (s := p) (n := n),
      Nat.succ_sub_succ, show p + (i+1) = (p+1)+i by omega]
    exact congrArg (p :: ·) (ih (p := p+1) (by omega))

structure Available (space : AddressSpace) (kind : AccessKind) (p : U64) (n : Nat) : Prop where
  low : p.toNat + n ≤ 2^47
  mapped : ∀ i, i < n → (space.lookup kind (p.toNat+i)).isSome

namespace Available

theorem left (h : Available space kind p n) (le : i ≤ n) :
    Available space kind p i := ⟨by have := h.low; omega, fun j lt => h.mapped _ (by omega)⟩

theorem add (h : Available space kind p n) (le : i ≤ n) :
    (p + Bits.ofNat 64 i).toNat = p.toNat + i := by
  have := h.low
  simp only [Bits.toNat, Bits.ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
  omega

theorem right (h : Available space kind p n) (le : i ≤ n) :
    Available space kind (p + Bits.ofNat 64 i) (n-i) := by
  have := h.low
  constructor
  · rw [h.add le]; omega
  · intro j lt
    rw [h.add le, Nat.add_assoc]
    exact h.mapped _ (by omega)

theorem inPage (h : Available space kind p n) (pos : 0 < n)
    (page : p.toNat % pageBytes + n ≤ pageBytes) :
    Resolves space (Physical.locateInPage p n ⟨kind, .user, .b64⟩)
      (some (space.loc kind p.toNat n)) := by
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.1 (h.mapped 0 pos)
  rw [Nat.add_zero] at found
  have := h.low
  rw [Physical.locateInPage]
  refine (Resolves.translate (by omega) found).bind ?_
  suffices List.range' a n = space.loc kind p.toNat n by rw [← this]; exact .ret _
  obtain ⟨m,mapped,rfl⟩ := Option.map_eq_some_iff.1 found
  refine located fun j lt => ?_
  have eq : (p.toNat+j) / pageBytes = p.toNat / pageBytes := by unfold pageBytes at *; omega
  rw [AddressSpace.lookup, eq, mapped, Option.map_some]
  exact congrArg some (by unfold PAddr; unfold pageBytes at *; omega)

theorem lines (h : Available space kind p n) (pos : 0 < n)
    (page : p.toNat % pageBytes + n ≤ pageBytes) :
    Resolves space (Physical.locateLines p n ⟨kind, .user, .b64⟩)
      (some (space.loc kind p.toNat n)) := by
  rw [Physical.locateLines]
  split
  · exact h.inPage pos page
  next crossed =>
    have lt := Nat.lt_of_not_ge (mt leb_iff.mpr crossed)
    have positive : 0 < lineBytes - p.toNat % lineBytes := by unfold lineBytes; omega
    generalize lineBytes - p.toNat % lineBytes = i at positive lt ⊢
    have le : i ≤ n := by omega
    refine Resolves.choice fun u => ?_
    cases u
    · exact h.inPage pos page
    · have left := (h.left le).inPage (by omega) (by omega)
      have right := (h.right le).inPage (by omega) (by rw [h.add le]; unfold pageBytes at *; omega)
      simp only [↓reduceIte]
      refine left.bind (right.bind ?_)
      rw [← splitLoc (space := space) (kind := kind) (p := p.toNat) le, ← h.add le]
      exact .ret _

end Available

end LeanExe.X86.Memory
