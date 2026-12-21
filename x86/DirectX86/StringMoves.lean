module

public import DirectX86.AliasCopy
public import DirectX86.PartSplit

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i n : Nat} {p v q w : U64}
    {plan : StringBatch} {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words} {xs : List (DataMove 64)}

def move (s : WpEnv) (p q : U64) (i : Nat) : DataMove 64 :=
  ⟨.memory (block s .read (addr p i)),block s .write (addr q i)⟩

def write (s : WpEnv) (v q : U64) (i : Nat) : DataMove 64 :=
  ⟨.value v,block s .write (addr q i)⟩

theorem copying (win : Window s r q) (lt : i < (r.gpr.get .rcx).toNat) (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p) (di : r.gpr.get .rdi = q)
    (a : WordAt s m .read (addr p i) v) (b : WordAt s m .write (addr q i) w) :
    Observes s m r (· = move s p q i) (copy.copy .ds i) := by
  rw [StringInstr.copy]
  refine Observes.bind ((copySource o df si a).parallel (copyTarget o df si di a b)) ?_
  exact Observes.bind (unaliased win lt o df si di a b) (.pure rfl)

theorem filling (o : Ordinary s.config r)
    (df : r.flags.df = false) (ax : r.gpr.get .rax = v) (di : r.gpr.get .rdi = q)
    (b : WordAt s m .write (addr q i) w) :
    Observes s m r (· = write s v q i) (fill.fill i) := by
  rw [StringInstr.fill]
  refine Observes.bind (.done (v := v) ?_ rfl) ?_
  · change Prog.ret (Bits.zext 64 (r.gpr.get .rax),r) = _
    rw [Bits.zext, BitVec.setWidth_eq, ax]
    rfl
  · exact Observes.bind (target (op := .stos .counted) o df di b) (.pure rfl)

theorem copied (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p)
    (a : WordAt s m .read (addr p i) v) :
    Observes s m r (· = (block s .read (addr p i),v)) (copy.loadCopied .ds i) := by
  rw [StringInstr.loadCopied]
  refine Observes.bind (copySource o df si a) ?_
  refine (atomicity (op := .movs .ds .counted) rfl).seq fun _ width => ?_
  exact Observes.bind (load width a) (.pure rfl)

def Matches (s : WpEnv) (fromPtr : Option U64) (q : U64) (vals : Words)
    (i : Nat) (d : DataMove 64) : Prop :=
  d.dst = block s .write (addr q i) ∧
  (d.src = .value (vals i).toBitVec ∨ ∃ p, fromPtr = some p ∧ d.src = .memory (block s .read (addr p i)))

def MatchesAll (s : WpEnv) (fromPtr : Option U64) (q : U64) (vals : Words)
    (xs : List (DataMove 64)) :=
  ∀ i (hi : i < xs.length), Matches s fromPtr q vals i xs[i]

theorem MatchesAll.take (h : MatchesAll s fromPtr q vals xs) (j : Nat) :
    MatchesAll s fromPtr q vals (xs.take j) := by
  intro i lt
  rw [List.getElem_take]
  exact h i _

def Found (s : WpEnv) (fromPtr : Option U64) (q : U64) (vals : Words) (plan : StringBatch)
    (xs : List (DataMove 64)) : Prop :=
  0 < xs.length ∧ xs.length ≤ plan.ahead + 1 ∧ MatchesAll s fromPtr q vals xs

open Batch

theorem found {f : Nat → DataMove 64} (matchesAt : ∀ i, Matches s fromPtr q vals i (f i))
    (got : Collected plan f xs) : Found s fromPtr q vals plan xs := by
  obtain ⟨n,pos,le,rfl⟩ := got
  refine ⟨by simpa [words],by simpa [words],?_⟩
  intro i hi
  simp only [words,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
  exact matchesAt i

def pair (s : WpEnv) (p : U64) (vals : Words) (i : Nat) :=
  (block s .read (addr p i),(vals i).toBitVec)

def mixed (flag redo : Bool) (a : List (Loc × U64)) (b : List Loc) : List (DataMove 64) :=
  ((a.zipIdx.map fun x =>
    if flag && (redo || x.2 != 0) then MoveSource.memory x.1.1 else .value x.1.2).zip b).map
    fun x => ⟨x.1,x.2⟩

theorem mixed_found {a : List (Loc × U64)} {b : List Loc} (flag : Bool)
    (ha : Collected plan (pair s p vals) a)
    (hb : Collected plan (fun i => block s .write (addr q i)) b) :
    Found s (some p) q vals plan (mixed flag plan.redo a b) := by
  obtain ⟨l,pl,hl,rfl⟩ := ha
  obtain ⟨n,pn,hn,rfl⟩ := hb
  refine ⟨?_,?_,?_⟩
  · simp [mixed,words]
    omega
  · simp only [mixed,words,List.length_map,List.length_zip,List.length_zipIdx,List.length_range']
    omega
  · intro i hi
    simp only [mixed,Matches,words,List.getElem_map,List.getElem_zip,List.getElem_range',
      List.getElem_zipIdx,Nat.one_mul,Nat.zero_add,pair]
    split
    · exact ⟨trivial,.inr ⟨p,rfl,rfl⟩⟩
    · exact ⟨trivial,.inl rfl⟩

variable (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p) (di : r.gpr.get .rdi = q)
    (a : ∀ i, i ≤ plan.ahead → WordAt s m .read (addr p i) (vals i).toBitVec)
    (b : ∀ i, i ≤ plan.ahead → WordAt s m .write (addr q i) (ws i).toBitVec)

include o df si di a b in
theorem copyLoaded :
    Observes s m r (Found s (some p) q vals plan) (copy.copyLoaded plan .ds) := by
  rw [StringInstr.copyLoaded]
  refine (Batch.read (f := pair s p vals) fun i hi => copied o df si (a i hi)).seq fun l hl => ?_
  refine (Batch.read (f := fun i => block s .write (addr q i)) fun i hi =>
    target (op := .movs .ds .counted) o df di (b i hi)).seq fun t ht => ?_
  exact .pure (mixed_found _ hl ht)

include o df si di a b in
theorem copyBatch (win : Window s r q) (fits : plan.ahead < (r.gpr.get .rcx).toNat) :
    Observes s m r (Found s (some p) q vals plan)
      (do if ← Sem.shows .accessesReorder then copy.copyLoaded plan .ds else StringInstr.batch plan (copy.copy .ds)) := by
  refine (Observes.shows _).seq fun flag _ => ?_
  cases flag
  · refine Reads.mono (Batch.read (f := move s p q) (plan := plan) fun i hi =>
      copying win (Nat.lt_of_le_of_lt hi fits) o df si di (a i hi) (b i hi)) ?_
    rintro ⟨l,u⟩ ⟨got,rfl⟩
    exact ⟨found (fun _ => ⟨rfl,.inr ⟨_,rfl,rfl⟩⟩) got,rfl⟩
  · exact copyLoaded o df si di a b

include o df di b in
theorem fillBatch (ax : r.gpr.get .rax = v) :
    Observes s m r (Found s none q (fun _ => ⟨v⟩) plan) (StringInstr.batch plan fill.fill) := by
  refine Reads.mono (Batch.read (f := write s v q) (plan := plan) fun i hi =>
    filling o df ax di (b i hi)) ?_
  rintro ⟨l,u⟩ ⟨got,rfl⟩
  exact ⟨found (fun _ => ⟨rfl,.inl rfl⟩) got,rfl⟩

#print axioms copying
#print axioms filling
#print axioms copied
#print axioms copyBatch
#print axioms fillBatch

end LeanExe.X86.Memory.String
