module

public import DirectX86.DispatchOps

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv
namespace LeanExe.X86.Memory

variable {s : WpEnv} {x : InstrState} {r : Regs} {p : U64} {n w : Nat}

private theorem located {space : AddressSpace} {kind : AccessKind} {addr a : Nat}
    (next : ∀ j, j < n → space.lookup kind (addr+j) = some (a+j)) :
    List.range' a n = space.loc kind addr n := by
  induction n generalizing a addr with
  | zero => rfl
  | succ n ih =>
    have first := next 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at first
    rw [List.range'_succ, AddressSpace.loc_succ first]
    refine congrArg (a :: ·) (ih ?_)
    intro j lt
    rw [Nat.add_assoc, Nat.add_assoc]
    exact next _ (by omega)

theorem whole {kind bytes Q}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind p.toNat bytes)
    (size : bytes.length = n) (pos : 0 < n) (within : p.toNat % 8 + n ≤ 8)
    (low : p.toNat + n ≤ 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind p.toNat bytes.length → loc.length = n →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (Sem.locate .ds p n kind) r x Q := by
  have span : Span p n := ⟨low, pos⟩
  have ⟨a, (found : s.space.lookup kind p.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min n (pageBytes - p.toNat % pageBytes) = n by unfold pageBytes; omega,
    ite_eq_left (by simp), Physical.locateLines, ite_eq_left (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain (by omega) found restarts (k _ ?_ List.length_range' ?_)))
  · rw [size]
    refine located ?_
    intro j lt
    have page : (p.toNat + j) / pageBytes = p.toNat / pageBytes := by unfold pageBytes; omega
    rw [AddressSpace.lookup, page, mapped, Option.map_some]
    exact congrArg some (by unfold pageBytes PAddr; omega)
  · intro cpu
    have all8 : Physical.within 8 (m.frame * pageBytes + p.toNat % pageBytes) n = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    rw [List.length_range']
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [List.range'_succ, List.headD_cons, Physical.tears, Physical.tearing, all8, ↓reduceIte]
      rfl

variable {v : Bits w} (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (width : w = 8*n) (pos : 0 < n) (within : p.toNat % 8 + n ≤ 8)
  (low : p.toNat + n ≤ 2 ^ 47)
include plain restarts width pos within low

theorem load {Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes) (k : Q v r x) :
    s.Runs (Sem.locate .ds p n .read) r x fun loc r y => s.Runs (Sem.load w loc) r y Q := by
  have size : v.toBytes.length = n := by rw [Encode.length_toBytes]; omega
  refine whole o plain restarts held size pos within low fun loc here len atomic => ?_
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split, atomic]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : v = 0#w ||| Bits.zext w (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, len, ← width, here, held.seen same, Encode.ofBytes_toBytes (by omega)]
    simp [Bits.zext]
  rwa [value] at k

theorem store {old Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old) (size : old.length = n)
    (k : Q () r { x with mem := s.space.store x.mem p.toNat v.toBytes }) :
    s.Runs (Sem.locate .ds p n .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
  refine whole o plain restarts held size pos within low fun loc here len atomic => ?_
  refine .bind (.done rfl (.lift ?_))
  have length : v.toBytes.length = n := by rw [Encode.length_toBytes]; omega
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, len, show w / 8 = n by omega]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, length, ← size, ← here, ← zip] at k
  rw [Physical.store, Physical.split, atomic]
  have single (a : Piece) : Physical.mayRepeat w [a] = .ret [a] := by
    simp only [Physical.mayRepeat, List.length_cons, List.length_nil,
      show (1 <ᵇ 1) = false from rfl, Bool.and_false]
    rfl
  change User.Wp _ _ _ _ _ (Physical.storePieces .plain v [⟨0, loc⟩]) x
  rw [Physical.storePieces, single]
  exact ⟨(places ▸ permits_loc :), (places ▸ held.writes :), k⟩

#print axioms load
#print axioms store

end LeanExe.X86.Memory
