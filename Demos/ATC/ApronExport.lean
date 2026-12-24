module

public import Demos.ATC.ApronVerified
public import Verified.Call

@[expose] public section

/-! The calls of `atcApron.wasm`.  `verdictCall`, `viewCall`, `proposalCall`, `cellCall`, and
`statusCall` state each export's run on every argument vector.  `Interface` states the module's
exports, types, and initial store and the runs of its calls, `Behavior` the results on arbitrary
words, and `Series` the agreement of the host's calls over any history with the independent
specification after every fact.

The module keeps no state between calls, and no call checks the host's duties.  The host keeps the
board words, the words of a cell for each party and place and of a status for each party, starting
from `WordBoard.empty`, whose words are all 0, and for each fact, in the order in which the facts
happened, it makes these calls (`WordBoard.apply`): (1) for a grant, `grantVerdict` with the
airport's words, the grant's words, the located word of the status of the grant's party, the
movement word of the presence in the leader's status, and the leader's cell on the movement area,
and otherwise the verdict word 0; (2) for an entry of `p` into `pl`, `escortView` with the airport's
words, the place word of `pl`, the escort's cell at `pl`, the escort's status, and the dispute word
of the escort's leader, then `proposal` with the airport's words, the party and place words, the
cell of `p` at `pl`, the status of `p`, that view, and the dispute word of `p`'s leader, whose clean
word (1 when no finding word is 1) it passes on, and otherwise the clean word 0; (3) `updateCell`
for each party and place, with the airport's words, the party and place words, the cell's words, the
word of the party's presence at that place, the fact's words, and the verdict and clean words of (1)
and (2); and (4) `updateStatus` for each party, with the party word, the status's words, and the
fact's words.  Every call for a fact reads the board words as they were before the fact, and the
host keeps the results of (3) and (4) as the next board.  `touches` and `Fact.observes` name the
cells and statuses that a fact can change, where `touches` reads each cell's own leader word before
the fact; `WordBoard.applyTouched` makes only their calls of (3) and (4) and gives the same board
words after every history (`runTouched_eq`).  On the words of this procedure every call returns code
0 (`Series`); a nonzero code shows that the host's words departed from it, and from then on no
theorem relates the board words to the specification.  The dispute word of `p` at `pl` is the
instruction word of the contested items of the cell, on the movement area, of the party that the
leader word of `p`'s cell at `pl` names.  A proposal outside a fact makes the calls of (2) on the
current board.  The duties of `Demos/ATC/ApronSpec.lean` on the facts themselves apply unchanged. -/

namespace Demos.ATC.Apron

open Wasm LeanExe.Pipeline

/-- Every run of function 84, `grantVerdict`, returns `out`, the verdict word and the code, and
keeps the store. -/
def Verdicted (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : AirportWords)
    (g : GrantWords) (located here : UInt64) (leader : CellWords) (out : UInt64 × UInt64) :
    Prop :=
  Runs false env mod 84 store ((a.list ++ g.list ++ [located, here] ++ leader.list).map
    Value.i64).reverse fun final vs => final = store ∧ vs = [.i64 out.2, .i64 out.1]

/-- Every run of function 85, `escortView`, returns `out`, the view's words and the code. -/
def Viewed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : AirportWords)
    (pl : UInt64) (c : CellWords) (s : StatusWords) (disputed : UInt64)
    (out : EscortWords × UInt64) : Prop :=
  Runs false env mod 85 store ((a.list ++ [pl] ++ c.list ++ s.list ++ [disputed]).map
    Value.i64).reverse fun final vs =>
      final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 86, `proposal`, returns `out`, the finding words and the code. -/
def Proposed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : AirportWords)
    (p pl : UInt64) (c : CellWords) (s : StatusWords) (e : EscortWords) (disputed : UInt64)
    (out : FindingsWords × UInt64) : Prop :=
  Runs false env mod 86 store ((a.list ++ [p, pl] ++ c.list ++ s.list ++ e.list ++
    [disputed]).map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 87, `updateCell`, returns `out`, the cell's words and the code. -/
def Updated (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : AirportWords)
    (p pl : UInt64) (c : CellWords) (here : UInt64) (x : ActWords) (v clean : UInt64)
    (out : CellWords × UInt64) : Prop :=
  Runs false env mod 87 store ((a.list ++ [p, pl] ++ c.list ++ [here] ++ x.list ++
    [v, clean]).map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 88, `updateStatus`, returns `out`, the status's words and the code. -/
def StatusUpdated (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (p : UInt64)
    (s : StatusWords) (x : ActWords) (out : StatusWords × UInt64) : Prop :=
  Runs false env mod 88 store (([p] ++ s.list ++ x.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

theorem verdictCall (env : HostEnv Unit) (store : Store Unit) (a : AirportWords) (g : GrantWords)
    (located here : UInt64) (leader : CellWords) :
    Verdicted compiled.module env store a g located here leader
      (grantVerdict a g located here leader) := by
  have h := compiled.grantVerdict.pure env store (a, g, located, here, leader)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem viewCall (env : HostEnv Unit) (store : Store Unit) (a : AirportWords) (pl : UInt64)
    (c : CellWords) (s : StatusWords) (disputed : UInt64) :
    Viewed compiled.module env store a pl c s disputed (escortView a pl c s disputed) := by
  have h := compiled.escortView.pure env store (a, pl, c, s, disputed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem proposalCall (env : HostEnv Unit) (store : Store Unit) (a : AirportWords) (p pl : UInt64)
    (c : CellWords) (s : StatusWords) (e : EscortWords) (disputed : UInt64) :
    Proposed compiled.module env store a p pl c s e disputed (proposal a p pl c s e disputed) := by
  have h := compiled.proposal.pure env store (a, p, pl, c, s, e, disputed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem cellCall (env : HostEnv Unit) (store : Store Unit) (a : AirportWords) (p pl : UInt64)
    (c : CellWords) (here : UInt64) (x : ActWords) (v clean : UInt64) :
    Updated compiled.module env store a p pl c here x v clean
      (updateCell a p pl c here x v clean) := by
  have h := compiled.updateCell.pure env store (a, p, pl, c, here, x, v, clean)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem statusCall (env : HostEnv Unit) (store : Store Unit) (p : UInt64) (s : StatusWords)
    (x : ActWords) :
    StatusUpdated compiled.module env store p s x (updateStatus p s x) := by
  have h := compiled.updateStatus.pure env store (p, s, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl


def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "grantVerdict", 84), (0, "escortView", 85),
    (0, "proposal", 86), (0, "updateCell", 87), (0, "updateStatus", 88), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "grantVerdict" = some 84 ∧ mod.findExport "escortView" = some 85 ∧
    mod.findExport "proposal" = some 86 ∧ mod.findExport "updateCell" = some 87 ∧
    mod.findExport "updateStatus" = some 88 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[84]? =
      some ⟨List.replicate 76 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[85]? =
      some ⟨List.replicate 72 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[86]? =
      some ⟨List.replicate 77 .i64, List.replicate 12 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[87]? =
      some ⟨List.replicate 84 .i64, List.replicate 32 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[88]? =
      some ⟨List.replicate 26 .i64, List.replicate 9 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store a g located here leader, Verdicted mod env store a g located here leader
      (grantVerdict a g located here leader)) ∧
    (∀ env store a pl c s disputed, Viewed mod env store a pl c s disputed
      (escortView a pl c s disputed)) ∧
    (∀ env store a p pl c s e disputed, Proposed mod env store a p pl c s e disputed
      (proposal a p pl c s e disputed)) ∧
    (∀ env store a p pl c here x v clean, Updated mod env store a p pl c here x v clean
      (updateCell a p pl c here x v clean)) ∧
    ∀ env store p s x, StatusUpdated mod env store p s x (updateStatus p s x)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, verdictCall, viewCall, proposalCall,
    cellCall, statusCall⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Arbitrary words -/

/-- The words encode an airport. -/
def IsAirport (w : AirportWords) : Prop := ∃ a, encodeAirport a = w

def IsGrant (w : GrantWords) : Prop := ∃ g, encodeGrant g = w

def IsCell (w : CellWords) : Prop := ∃ c, encodeCell c = w

def IsStatus (w : StatusWords) : Prop := ∃ s, encodeStatus s = w

def IsEscort (w : EscortWords) : Prop := ∃ e, encodeEscort e = w

/-- The words encode a fact: the tags and flags are in range, the grant's words among them, and
every field that the fact's kind does not use is 0. -/
def IsFact (w : ActWords) : Prop := ∃ f : Fact, encodeAct f.act = w

def IsParty (w : UInt64) : Prop := ∃ p, partyWord p = w

def IsPlace (w : UInt64) : Prop := ∃ pl, placeWord pl = w

def IsVerdict (w : UInt64) : Prop := ∃ v, verdictWord v = w

def IsFlag (w : UInt64) : Prop := ∃ b, bit b = w

/-- The reply of `grantVerdict` to any words: code 1 for words that encode no airport, 6 for
words that encode no grant, 8 for a located or presence word other than 0 and 1, 3 for words that
encode no cell, with the verdict word 0 (untrusted), and otherwise code 0 with the word of the
source verdict on the decoded values. -/
structure VerdictRaw (a : AirportWords) (g : GrantWords) (located here : UInt64)
    (leader : CellWords) (out : UInt64 × UInt64) : Prop where
  airport : out.2 = 1 ↔ ¬ IsAirport a
  grant : out.2 = 6 ↔ IsAirport a ∧ ¬ IsGrant g
  flag : out.2 = 8 ↔ IsAirport a ∧ IsGrant g ∧ ¬ (IsFlag located ∧ IsFlag here)
  cell : out.2 = 3 ↔ IsAirport a ∧ IsGrant g ∧ IsFlag located ∧ IsFlag here ∧ ¬ IsCell leader
  valid : out.2 = 0 ↔ IsAirport a ∧ IsGrant g ∧ IsFlag located ∧ IsFlag here ∧ IsCell leader
  malformed : out.2 ≠ 0 → out.1 = 0
  source : ∀ a' g' lb hb c', encodeAirport a' = a → encodeGrant g' = g → bit lb = located →
    bit hb = here → encodeCell c' = leader → out = (verdictWord (verdict a' g' lb hb c'), 0)

/-- The reply of `escortView` to any words: code 1, 2, 3, 4, or 8 for the first input that
encodes no airport, place, cell, status, or flag, with the empty view, and otherwise code 0 with
the words of the source view. -/
structure ViewRaw (a : AirportWords) (pl : UInt64) (c : CellWords) (s : StatusWords)
    (disputed : UInt64) (out : EscortWords × UInt64) : Prop where
  airport : out.2 = 1 ↔ ¬ IsAirport a
  place : out.2 = 2 ↔ IsAirport a ∧ ¬ IsPlace pl
  cell : out.2 = 3 ↔ IsAirport a ∧ IsPlace pl ∧ ¬ IsCell c
  status : out.2 = 4 ↔ IsAirport a ∧ IsPlace pl ∧ IsCell c ∧ ¬ IsStatus s
  flag : out.2 = 8 ↔ IsAirport a ∧ IsPlace pl ∧ IsCell c ∧ IsStatus s ∧ ¬ IsFlag disputed
  valid : out.2 = 0 ↔ IsAirport a ∧ IsPlace pl ∧ IsCell c ∧ IsStatus s ∧ IsFlag disputed
  malformed : out.2 ≠ 0 → out.1 = ⟨0, 0, 0, 0⟩
  source : ∀ a' pl' c' s' db, encodeAirport a' = a → placeWord pl' = pl → encodeCell c' = c →
    encodeStatus s' = s → bit db = disputed →
    out = (encodeEscort (escortAt a' pl' c' s' db), 0)

/-- The reply of `proposal` to any words: code 1, 2, 3, 4, 7, or 8 for the first input that
encodes no airport, party and place, cell, status, escort view, or flag, with every finding word
1, and otherwise code 0 with the words of the source findings. -/
structure ProposalRaw (a : AirportWords) (p pl : UInt64) (c : CellWords) (s : StatusWords)
    (e : EscortWords) (disputed : UInt64) (out : FindingsWords × UInt64) : Prop where
  airport : out.2 = 1 ↔ ¬ IsAirport a
  key : out.2 = 2 ↔ IsAirport a ∧ ¬ (IsParty p ∧ IsPlace pl)
  cell : out.2 = 3 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ ¬ IsCell c
  status : out.2 = 4 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ ¬ IsStatus s
  escort : out.2 = 7 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ IsStatus s ∧
    ¬ IsEscort e
  flag : out.2 = 8 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ IsStatus s ∧
    IsEscort e ∧ ¬ IsFlag disputed
  valid : out.2 = 0 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ IsStatus s ∧
    IsEscort e ∧ IsFlag disputed
  malformed : out.2 ≠ 0 → out.1 = everyFinding
  source : ∀ a' p' pl' c' s' e' db, encodeAirport a' = a → partyWord p' = p →
    placeWord pl' = pl → encodeCell c' = c → encodeStatus s' = s → encodeEscort e' = e →
    bit db = disputed → out = (encodeFindings (findings a' p' pl' c' s' e' db), 0)

/-- The reply of `updateCell` to any words: code 1, 2, 3, 5, 9, or 8 for the first input that
encodes no airport, party and place, cell, fact, verdict, or flags, with the cell words as
received, and otherwise code 0 with the words of the source cell after the fact. -/
structure CellRaw (a : AirportWords) (p pl : UInt64) (c : CellWords) (here : UInt64)
    (x : ActWords) (v clean : UInt64) (out : CellWords × UInt64) : Prop where
  airport : out.2 = 1 ↔ ¬ IsAirport a
  key : out.2 = 2 ↔ IsAirport a ∧ ¬ (IsParty p ∧ IsPlace pl)
  cell : out.2 = 3 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ ¬ IsCell c
  fact : out.2 = 5 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ ¬ IsFact x
  verdict : out.2 = 9 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ IsFact x ∧
    ¬ IsVerdict v
  flag : out.2 = 8 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ IsFact x ∧
    IsVerdict v ∧ ¬ (IsFlag here ∧ IsFlag clean)
  valid : out.2 = 0 ↔ IsAirport a ∧ IsParty p ∧ IsPlace pl ∧ IsCell c ∧ IsFact x ∧
    IsVerdict v ∧ IsFlag here ∧ IsFlag clean
  malformed : out.2 ≠ 0 → out.1 = c
  source : ∀ a' p' pl' c' hb (f : Fact) v' cb, encodeAirport a' = a → partyWord p' = p →
    placeWord pl' = pl → encodeCell c' = c → bit hb = here → encodeAct f.act = x →
    verdictWord v' = v → bit cb = clean →
    out = (encodeCell (cellStep a' p' pl' c' hb f.act v' cb), 0)

/-- The reply of `updateStatus` to any words: code 2, 4, or 5 for the first input that encodes
no party, status, or fact, with the status words as received, and otherwise code 0 with the
words of the source status after the fact. -/
structure StatusRaw (p : UInt64) (s : StatusWords) (x : ActWords) (out : StatusWords × UInt64) :
    Prop where
  party : out.2 = 2 ↔ ¬ IsParty p
  status : out.2 = 4 ↔ IsParty p ∧ ¬ IsStatus s
  fact : out.2 = 5 ↔ IsParty p ∧ IsStatus s ∧ ¬ IsFact x
  valid : out.2 = 0 ↔ IsParty p ∧ IsStatus s ∧ IsFact x
  malformed : out.2 ≠ 0 → out.1 = s
  source : ∀ p' s' (f : Fact), partyWord p' = p → encodeStatus s' = s → encodeAct f.act = x →
    out = (encodeStatus (statusStep p' s' f.act), 0)

theorem isAirport_iff {w : AirportWords} : IsAirport w ↔ airportOk w = true := airportOk_iff.symm
theorem isGrant_iff {w : GrantWords} : IsGrant w ↔ grantOk w = true := grantOk_iff.symm
theorem isCell_iff {w : CellWords} : IsCell w ↔ cellOk w = true := cellOk_iff.symm
theorem isStatus_iff {w : StatusWords} : IsStatus w ↔ statusOk w = true := statusOk_iff.symm
theorem isEscort_iff {w : EscortWords} : IsEscort w ↔ escortOk w = true := escortOk_iff.symm
theorem isFact_iff {w : ActWords} : IsFact w ↔ actOk w = true := actOk_iff.symm
theorem isParty_iff {w : UInt64} : IsParty w ↔ partyOk w = true := partyOk_iff.symm
theorem isPlace_iff {w : UInt64} : IsPlace w ↔ placeOk w = true := placeOk_iff.symm
theorem isVerdict_iff {w : UInt64} : IsVerdict w ↔ verdictOk w = true := verdictOk_iff.symm
theorem isFlag_iff {w : UInt64} : IsFlag w ↔ flagOk w = true := flagOk_iff.symm

theorem grantVerdict_raw (a : AirportWords) (g : GrantWords) (located here : UInt64)
    (leader : CellWords) :
    VerdictRaw a g located here leader (grantVerdict a g located here leader) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro a' g' lb hb c' rfl rfl rfl rfl rfl
    exact grantVerdict_values a' g' lb hb c'
  all_goals try simp only [isAirport_iff, isGrant_iff, isCell_iff, isFlag_iff]
  all_goals unfold grantVerdict
  all_goals cases airportOk a <;> cases grantOk g <;> cases flagOk located <;>
    cases flagOk here <;> cases cellOk leader <;> simp

theorem escortView_raw (a : AirportWords) (pl : UInt64) (c : CellWords) (s : StatusWords)
    (disputed : UInt64) : ViewRaw a pl c s disputed (escortView a pl c s disputed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro a' pl' c' s' db rfl rfl rfl rfl rfl
    exact escortView_values a' pl' c' s' db
  all_goals try simp only [isAirport_iff, isPlace_iff, isCell_iff, isStatus_iff, isFlag_iff]
  all_goals unfold escortView
  all_goals cases airportOk a <;> cases placeOk pl <;> cases cellOk c <;> cases statusOk s <;>
    cases flagOk disputed <;> simp

theorem proposal_raw (a : AirportWords) (p pl : UInt64) (c : CellWords) (s : StatusWords)
    (e : EscortWords) (disputed : UInt64) :
    ProposalRaw a p pl c s e disputed (proposal a p pl c s e disputed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro a' p' pl' c' s' e' db rfl rfl rfl rfl rfl rfl rfl
    exact proposal_values a' p' pl' c' s' e' db
  all_goals try simp only [isAirport_iff, isParty_iff, isPlace_iff, isCell_iff, isStatus_iff,
    isEscort_iff, isFlag_iff]
  all_goals unfold proposal
  all_goals cases airportOk a <;> cases partyOk p <;> cases placeOk pl <;> cases cellOk c <;>
    cases statusOk s <;> cases escortOk e <;> cases flagOk disputed <;> simp [everyFinding]

theorem updateCell_raw (a : AirportWords) (p pl : UInt64) (c : CellWords) (here : UInt64)
    (x : ActWords) (v clean : UInt64) :
    CellRaw a p pl c here x v clean (updateCell a p pl c here x v clean) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro a' p' pl' c' hb f v' cb rfl rfl rfl rfl rfl rfl rfl rfl
    exact updateCell_values a' p' pl' c' hb f v' cb
  all_goals try simp only [isAirport_iff, isParty_iff, isPlace_iff, isCell_iff, isFact_iff,
    isVerdict_iff, isFlag_iff]
  all_goals unfold updateCell
  all_goals cases airportOk a <;> cases partyOk p <;> cases placeOk pl <;> cases cellOk c <;>
    cases actOk x <;> cases verdictOk v <;> cases flagOk here <;> cases flagOk clean <;> simp

theorem updateStatus_raw (p : UInt64) (s : StatusWords) (x : ActWords) :
    StatusRaw p s x (updateStatus p s x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro p' s' f rfl rfl rfl
    exact updateStatus_values p' s' f
  all_goals try simp only [isParty_iff, isStatus_iff, isFact_iff]
  all_goals unfold updateStatus
  all_goals cases partyOk p <;> cases statusOk s <;> cases actOk x <;> simp

/-- Arbitrary words: every call returns results that `VerdictRaw`, `ViewRaw`, `ProposalRaw`,
`CellRaw`, and `StatusRaw` describe. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ a g located here leader, ∃ out, Verdicted mod env store a g located here leader out ∧
      VerdictRaw a g located here leader out) ∧
    (∀ a pl c s disputed, ∃ out, Viewed mod env store a pl c s disputed out ∧
      ViewRaw a pl c s disputed out) ∧
    (∀ a p pl c s e disputed, ∃ out, Proposed mod env store a p pl c s e disputed out ∧
      ProposalRaw a p pl c s e disputed out) ∧
    (∀ a p pl c here x v clean, ∃ out, Updated mod env store a p pl c here x v clean out ∧
      CellRaw a p pl c here x v clean out) ∧
    ∀ p s x, ∃ out, StatusUpdated mod env store p s x out ∧ StatusRaw p s x out

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun a g located here leader => ⟨_, verdictCall env store a g located here leader,
      grantVerdict_raw a g located here leader⟩,
    fun a pl c s disputed => ⟨_, viewCall env store a pl c s disputed,
      escortView_raw a pl c s disputed⟩,
    fun a p pl c s e disputed => ⟨_, proposalCall env store a p pl c s e disputed,
      proposal_raw a p pl c s e disputed⟩,
    fun a p pl c here x v clean => ⟨_, cellCall env store a p pl c here x v clean,
      updateCell_raw a p pl c here x v clean⟩,
    fun p s x => ⟨_, statusCall env store p s x, updateStatus_raw p s x⟩⟩


/-! ## The host's calls over a history -/

/-- The calls of the host for the fact `f` on the board words `b`, ending in the board words `b'`:
for a grant the `grantVerdict` call, whose verdict word it passes on; for an entry the
`escortView` and `proposal` calls, whose clean word it passes on; an `updateCell` call for each
party and place, which returns the cell words of `b'`; and an `updateStatus` call for each party,
which returns its status words.  Every call returns code 0. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : Airport)
    (b : WordBoard) (f : Fact) (b' : WordBoard) : Prop :=
  (∀ g, f = .grant g → Verdicted mod env store (encodeAirport a) (encodeGrant g)
      (b.status g.party).located (b.status g.leader).present.movement
      (b.cell g.leader .movement) (b.verdict (encodeAirport a) (encodeAct f.act), 0)) ∧
    (∀ p pl, f = .enter p pl →
      Viewed mod env store (encodeAirport a) (placeWord pl) (b.cell .escort pl)
        (b.status .escort) (b.disputed .escort pl) (b.view (encodeAirport a) pl, 0) ∧
      Proposed mod env store (encodeAirport a) (partyWord p) (placeWord pl) (b.cell p pl)
        (b.status p) (b.view (encodeAirport a) pl) (b.disputed p pl)
        (b.findings (encodeAirport a) p pl, 0)) ∧
    (∀ q r, Updated mod env store (encodeAirport a) (partyWord q) (placeWord r) (b.cell q r)
      ((b.status q).present.at r) (encodeAct f.act) (b.verdict (encodeAirport a) (encodeAct f.act))
      (b.clean (encodeAirport a) (encodeAct f.act)) (b'.cell q r, 0)) ∧
    ∀ q, StatusUpdated mod env store (partyWord q) (b.status q) (encodeAct f.act) (b'.status q, 0)

theorem judge_refused {a : Airport} {b : Board} {h : List Fact} (rep : Represents a b h)
    (g : Grant) :
    b.judge a (Fact.grant g).act = .refused ↔
      Trusted a h g ∧ g.item = .instruction ∧ g.follows = true ∧ ¬ Outside a h g ∧
        ¬ Leads a h g := by
  rw [judge_grant]
  unfold verdict
  have ht := trusted_iff rep g
  have ho := outside_iff rep g
  have hl := leads_iff rep g
  by_cases t : Trusted a h g
  · rw [ite_eq_left (ht.mpr t)]
    by_cases fi : g.item = .instruction ∧ g.follows = true
    · have c : (g.item == .instruction && g.follows) = true := by simp [fi.1, fi.2]
      rw [ite_eq_left c]
      by_cases o : Outside a h g
      · rw [ite_eq_left (ho.mpr o)]
        exact iff_of_false (by decide) fun x => x.2.2.2.1 o
      · rw [ite_eq_right (fun x => o (ho.mp x))]
        by_cases l : Leads a h g
        · rw [ite_eq_left (hl.mpr l)]
          exact iff_of_false (by decide) fun x => x.2.2.2.2 l
        · rw [ite_eq_right (fun x => l (hl.mp x))]
          exact iff_of_true rfl ⟨t, fi.1, fi.2, o, l⟩
    · have c : ¬ (g.item == .instruction && g.follows) = true := by
        intro x
        simp only [Bool.and_eq_true, beq_iff_eq] at x
        exact fi x
      rw [ite_eq_right c]
      exact iff_of_false (by decide) fun x => fi ⟨x.2.1, x.2.2.1⟩
  · rw [ite_eq_right (fun x => t (ht.mp x))]
    exact iff_of_false (by decide) fun x => t x.1

/-- The verdict word `v` of the grant `g` after the history `h` means what the specification
says of `g`: 0 exactly when `g` is not trusted, 1 exactly when it is a trusted following
instruction on a basis outside this model, 2 exactly when it is a trusted following instruction
on a basis inside the model whose leader fails `Leads`, and 3 exactly when it is valid. -/
def Judged (a : Airport) (h : List Fact) (g : Grant) (v : UInt64) : Prop :=
  (v = 0 ↔ ¬ Trusted a h g) ∧
    (v = 1 ↔ Trusted a h g ∧ g.item = .instruction ∧ g.follows = true ∧ Outside a h g) ∧
    (v = 2 ↔ Trusted a h g ∧ g.item = .instruction ∧ g.follows = true ∧ ¬ Outside a h g ∧
      ¬ Leads a h g) ∧
    (v = 3 ↔ Valid a h g)

theorem judged {a : Airport} {b : Board} {h : List Fact} (rep : Represents a b h) (g : Grant) :
    Judged a h g (verdictWord (b.judge a (Fact.grant g).act)) := by
  have u := judge_untrusted rep g
  have o := judge_outside rep g
  have r := judge_refused rep g
  have v := judge_valid rep g
  cases e : b.judge a (Fact.grant g).act <;> rw [e] at u o r v <;>
    simp only [verdictWord] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [reduceCtorEq, false_iff, true_iff] at u o r v <;>
    first | exact iff_of_true rfl (by grind) | exact iff_of_false (by decide) (by grind)

/-- The board words agree with the specification after the history `h`: for each party and
place, the presence word is 1 exactly when the party is there, the unresolved word is 1 exactly
when its entry there is unresolved, and the calls of a proposal of its entry return code 0,
finding words 1 exactly for the requirements that fail, and a clean word 1 exactly when the entry
has the evidence that it needs; and for each grant, the `grantVerdict` call on the board words
returns code 0 and a verdict word whose meaning `Judged` states. -/
def Agrees (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : Airport)
    (h : List Fact) (b : WordBoard) : Prop :=
  (∀ g : Grant, Verdicted mod env store (encodeAirport a) (encodeGrant g)
      (b.status g.party).located (b.status g.leader).present.movement
      (b.cell g.leader .movement) (b.verdict (encodeAirport a) (encodeAct (Fact.grant g).act), 0) ∧
    Judged a h g (b.verdict (encodeAirport a) (encodeAct (Fact.grant g).act))) ∧
  ∀ p pl, ((b.status p).present.at pl = 1 ↔ Present h p pl) ∧
    ((b.cell p pl).unresolved = 1 ↔ Unresolved a h p pl) ∧
    Viewed mod env store (encodeAirport a) (placeWord pl) (b.cell .escort pl) (b.status .escort)
      (b.disputed .escort pl) (b.view (encodeAirport a) pl, 0) ∧
    Proposed mod env store (encodeAirport a) (partyWord p) (placeWord pl) (b.cell p pl)
      (b.status p) (b.view (encodeAirport a) pl) (b.disputed p pl)
      (b.findings (encodeAirport a) p pl, 0) ∧
    (∀ k, (b.findings (encodeAirport a) p pl).get k = 1 ↔ Missing a h p pl k) ∧
    (cleanWord (b.findings (encodeAirport a) p pl) = 1 ↔ Authorized a h p pl)

/-- The calls for the facts `fs`, oldest first, after the history `h` from the board words `b`;
each fact's calls start from the board words that the previous fact's calls returned, those
board words are the host procedure's `WordBoard.apply`, and the board words after each fact agree
with the specification. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : Airport) :
    List Fact → WordBoard → List Fact → Prop
  | _, _, [] => True
  | h, b, f :: fs => ∃ b', b' = b.apply (encodeAirport a) (encodeAct f.act) ∧
      Answers mod env store a b f b' ∧ Agrees mod env store a (f :: h) b' ∧
      Calls mod env store a (f :: h) b' fs

theorem view_reply (a : Airport) (b : Board) (pl : Place) :
    escortView (encodeAirport a) (placeWord pl) ((encodeBoard b).cell .escort pl)
        ((encodeBoard b).status .escort) ((encodeBoard b).disputed .escort pl) =
      ((encodeBoard b).view (encodeAirport a) pl, 0) := by
  rw [view_encode, disputed_encode]
  exact escortView_values a pl _ _ _

theorem proposal_reply (a : Airport) (b : Board) (p : Party) (pl : Place) :
    proposal (encodeAirport a) (partyWord p) (placeWord pl) ((encodeBoard b).cell p pl)
        ((encodeBoard b).status p) ((encodeBoard b).view (encodeAirport a) pl)
        ((encodeBoard b).disputed p pl) =
      ((encodeBoard b).findings (encodeAirport a) p pl, 0) := by
  rw [findings_encode, view_encode, disputed_encode]
  exact proposal_values a p pl _ _ _ _

theorem cell_reply (a : Airport) (b : Board) (f : Fact) (q : Party) (r : Place) :
    updateCell (encodeAirport a) (partyWord q) (placeWord r) ((encodeBoard b).cell q r)
        (((encodeBoard b).status q).present.at r) (encodeAct f.act)
        ((encodeBoard b).verdict (encodeAirport a) (encodeAct f.act))
        ((encodeBoard b).clean (encodeAirport a) (encodeAct f.act)) =
      ((encodeBoard (step a b f)).cell q r, 0) := by
  rw [verdict_encode, clean_encode]
  show updateCell _ _ _ (encodeCell (b.cell q r)) ((encodeStatus (b.status q)).present.at r)
    _ _ _ = _
  rw [show (encodeStatus (b.status q)).present.at r = bit ((b.status q).present.has r) from
    encodePlaces_at _ _, updateCell_values]
  rfl

theorem status_reply (a : Airport) (b : Board) (f : Fact) (q : Party) :
    updateStatus (partyWord q) ((encodeBoard b).status q) (encodeAct f.act) =
      ((encodeBoard (step a b f)).status q, 0) := by
  show updateStatus _ (encodeStatus (b.status q)) _ = _
  rw [updateStatus_values]
  rfl

theorem verdict_reply (a : Airport) (b : Board) (g : Grant) :
    grantVerdict (encodeAirport a) (encodeGrant g) ((encodeBoard b).status g.party).located
        ((encodeBoard b).status g.leader).present.movement
        ((encodeBoard b).cell g.leader .movement) =
      ((encodeBoard b).verdict (encodeAirport a) (encodeAct (Fact.grant g).act), 0) := by
  rw [verdict_encode]
  exact grantVerdict_values a g _ _ _

theorem answers (env : HostEnv Unit) (store : Store Unit) (a : Airport) (b : Board) (f : Fact) :
    Answers compiled.module env store a (encodeBoard b) f (encodeBoard (step a b f)) := by
  refine ⟨fun g e => ?_, fun p pl e => ?_, fun q r => ?_, fun q => ?_⟩
  · subst e
    rw [← verdict_reply]
    exact verdictCall env store _ _ _ _ _
  · refine ⟨?_, ?_⟩
    · rw [← view_reply]
      exact viewCall env store _ _ _ _ _
    · rw [← proposal_reply]
      exact proposalCall env store _ _ _ _ _ _ _
  · rw [← cell_reply]
    exact cellCall env store _ _ _ _ _ _ _ _
  · rw [← status_reply a b f]
    exact statusCall env store _ _ _

theorem agrees (env : HostEnv Unit) (store : Store Unit) (a : Airport) (h : List Fact) :
    Agrees compiled.module env store a h (encodeBoard (run a h)) := by
  refine ⟨fun g => ⟨?_, ?_⟩, fun p pl => ?_⟩
  · rw [← verdict_reply]
    exact verdictCall env store _ _ _ _ _
  · rw [verdict_encode]
    exact judged (run_represents a h) g
  refine ⟨?_, ?_, ?_, ?_, fun k => ?_, ?_⟩
  · rw [← runWords_encode]
    exact words_present a h p pl
  · rw [← runWords_encode]
    exact words_unresolved a h p pl
  · rw [← view_reply]
    exact viewCall env store _ _ _ _ _
  · rw [← proposal_reply]
    exact proposalCall env store _ _ _ _ _ _ _
  · rw [← runWords_encode]
    exact words_findings a h p pl k
  · rw [← runWords_encode]
    exact words_clean a h p pl

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (a : Airport) :
    ∀ (h fs : List Fact), Calls compiled.module env store a h (encodeBoard (run a h)) fs
  | _, [] => trivial
  | h, f :: fs => ⟨_, (apply_encode a (run a h) f).symm, answers env store a (run a h) f,
      agrees env store a (f :: h), calls_from env store a (f :: h) fs⟩

/-- For every airport and every history, oldest first, the host's calls from the empty board words
agree with the specification before the first fact and after every fact. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (a : Airport) (fs : List Fact),
    Agrees mod env store a [] WordBoard.empty ∧ Calls mod env store a [] WordBoard.empty fs

theorem series : Series compiled.module :=
  fun env store a fs => ⟨agrees env store a [], calls_from env store a [] fs⟩


/-! ## The trip through the calls -/

theorem present_word (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    ((runWords a h).status p).present.at pl = 0 ↔ ¬ Present h p pl := by
  rw [← (run_represents a h).present, runWords_encode]
  show (encodePlaces ((run a h).status p).present).at pl = 0 ↔ _
  rw [encodePlaces_at]
  cases ((run a h).status p).present.has pl <;> decide

theorem unresolved_word (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    ((runWords a h).cell p pl).unresolved = 0 ↔ ¬ Unresolved a h p pl := by
  rw [← (run_represents a h).unresolved, runWords_encode]
  show bit ((run a h).cell p pl).unresolved = 0 ↔ _
  cases ((run a h).cell p pl).unresolved <;> decide

/-- The trip of `Demos.ATC.Apron.Cases.trip` through the calls: the host's calls for each of its
facts exist and agree with the specification after every fact, from board words that are the
host procedure's, so that the board words after the trip are `runWords` of its history; at the
end the aircraft's presence word at its gate is 1 and on the movement area 0, and no unresolved
word is 1; before the crossing the instruction word of the aircraft's proposal for the movement
area is 1, and after the tower's instruction its clean word is 1. -/
theorem trip_run (env : HostEnv Unit) (store : Store Unit) :
    Calls compiled.module env store Cases.field [] WordBoard.empty Cases.trip ∧
    ((runWords Cases.field (Cases.after Cases.trip)).status .aircraft).present.at .parking = 1 ∧
    ((runWords Cases.field (Cases.after Cases.trip)).status .aircraft).present.at .movement =
      0 ∧
    (∀ p pl, ((runWords Cases.field (Cases.after Cases.trip)).cell p pl).unresolved = 0) ∧
    ((runWords Cases.field (Cases.after (Cases.gate ++ Cases.pushback))).findings
        (encodeAirport Cases.field) .aircraft .movement).get .instruction = 1 ∧
    cleanWord ((runWords Cases.field (Cases.after (Cases.gate ++ Cases.pushback ++
      [.locate .aircraft, .grant (Cases.instruct .aircraft .ramp)]))).findings
        (encodeAirport Cases.field) .aircraft .movement) = 1 := by
  obtain ⟨parked, off, _, _⟩ := Cases.trip_end
  have refused : Missing Cases.field (Cases.after (Cases.gate ++ Cases.pushback)) .aircraft
      .movement .instruction := (decide_iff _ _ _ _ _).mp (by
    show (Cases.check Cases.field (Cases.gate ++ Cases.pushback) .aircraft .movement).get
      .instruction = true
    rw [Cases.trip_boundary.2]
    rfl)
  exact ⟨(series env store Cases.field Cases.trip).2, (words_present _ _ _ _).mpr parked,
    (present_word _ _ _ _).mpr off,
    fun p pl => (unresolved_word _ _ _ _).mpr (Cases.trip_clean p pl),
    (words_findings _ _ _ _ _).mpr refused, (words_clean _ _ _ _).mpr Cases.trip_boundary.1⟩

/-- After any history, a presence word of 1 stays 1, and an unresolved word of 1 stays 1, through
any later facts without a clear of the party from the place. -/
theorem words_until_clear (a : Airport) (h newer : List Fact) (p : Party) (pl : Place)
    (absent : ∀ f ∈ newer, f ≠ .clear p pl) :
    (((runWords a h).status p).present.at pl = 1 →
      ((runWords a (newer ++ h)).status p).present.at pl = 1) ∧
    (((runWords a h).cell p pl).unresolved = 1 →
      ((runWords a (newer ++ h)).cell p pl).unresolved = 1) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact (words_present _ _ _ _).mpr
      (present_until_clear ((words_present _ _ _ _).mp x) absent)
  · exact (words_unresolved _ _ _ _).mpr
      (unresolved_until_clear ((words_unresolved _ _ _ _).mp x) absent)

/-- The words of the tower's instruction to the aircraft in the trip, after the tower determined
its position on the ramp: the airport's words and the grant fact's words; the host's words for
the aircraft's cell on the movement area, its status, its dispute word, and the empty view of the
escort there; and the calls on them.  Before the instruction the proposal of the crossing has the
instruction finding, the fourth finding word.  The verdict call, with the aircraft's own cell as
the leader's cell and its presence word on the movement area, returns 3 (valid); the cell update
records the instruction, its scope word 2 (the ramp), and the steady word; and the status keeps
its words. -/
theorem instruction_words :
    let b := runWords Cases.field (Cases.after (Cases.gate ++ Cases.pushback ++
      [.locate .aircraft]))
    let a : AirportWords := ⟨1, 1, 1, 3, 1, 3, 2, 2, ⟨0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0⟩,
      ⟨0, 0, 0, 0, 1, 0⟩, ⟨1, 1, 1, 0, 0, 0⟩⟩
    let zero : ItemsWords := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let blank : CellWords := ⟨0, zero, zero, ⟨0, 0, 0⟩, 0, 0, 0, 0, 0⟩
    let cell : CellWords := ⟨0, ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, zero, ⟨0, 0, 2⟩, 1, 0, 0, 0, 0⟩
    let status : StatusWords := ⟨0, 0, 1, ⟨0, 0, 1, 0, 0⟩⟩
    let g : GrantWords := ⟨0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2⟩
    let x : ActWords := ⟨2, 0, 0, 0, g, 0⟩
    encodeAirport Cases.field = a ∧ encodeGrant (Cases.instruct .aircraft .ramp) = g ∧
    encodeAct (Fact.grant (Cases.instruct .aircraft .ramp)).act = x ∧
    b.cell .aircraft .movement = blank ∧ b.status .aircraft = status ∧
    b.disputed .aircraft .movement = 0 ∧ b.view a .movement = ⟨0, 0, 0, 0⟩ ∧
    proposal a 0 3 blank status ⟨0, 0, 0, 0⟩ 0 = (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩, 0) ∧
    grantVerdict a g 1 0 blank = (3, 0) ∧
    updateCell a 0 3 blank 0 x 3 0 = (cell, 0) ∧
    updateStatus 0 status x = (status, 0) := by
  decide +kernel

/-- The words of the crossing into the movement area in the trip, after the tower's instruction:
the airport's words and the entry's words; the host's words for the aircraft's cell on the
movement area, its status, the escort's cell there, its status, and the dispute words; and the
calls on them.  The escort's view is empty, the proposal has no finding, the cell keeps its words
with the unresolved word 0, and the status records the presence on the movement area and clears
the determined position. -/
theorem crossing_words :
    let b := runWords Cases.field (Cases.after (Cases.gate ++ Cases.pushback ++
      [.locate .aircraft, .grant (Cases.instruct .aircraft .ramp)]))
    let a : AirportWords := ⟨1, 1, 1, 3, 1, 3, 2, 2, ⟨0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0⟩,
      ⟨0, 0, 0, 0, 1, 0⟩, ⟨1, 1, 1, 0, 0, 0⟩⟩
    let zero : ItemsWords := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let cell : CellWords := ⟨0, ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, zero, ⟨0, 0, 2⟩, 1, 0, 0, 0, 0⟩
    let blank : CellWords := ⟨0, zero, zero, ⟨0, 0, 0⟩, 0, 0, 0, 0, 0⟩
    let status : StatusWords := ⟨0, 0, 1, ⟨0, 0, 1, 0, 0⟩⟩
    let away : StatusWords := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0⟩⟩
    let x : ActWords := ⟨0, 0, 3, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0⟩
    encodeAirport Cases.field = a ∧ encodeAct (Fact.enter .aircraft .movement).act = x ∧
    b.cell .aircraft .movement = cell ∧ b.status .aircraft = status ∧
    b.cell .escort .movement = blank ∧ b.status .escort = away ∧
    b.disputed .aircraft .movement = 0 ∧ b.disputed .escort .movement = 0 ∧
    escortView a 3 blank away 0 = (⟨0, 0, 0, 0⟩, 0) ∧
    proposal a 0 3 cell status ⟨0, 0, 0, 0⟩ 0 = (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0) ∧
    updateCell a 0 3 cell 0 x 0 1 = (cell, 0) ∧
    updateStatus 0 status x = (⟨0, 0, 0, ⟨0, 0, 1, 1, 0⟩⟩, 0) := by
  decide +kernel

/-! ## Keys that a fact leaves unchanged -/

/-- The fact `f` can change the cell of `q` at `r`, whose terms name `leader`: a fact about `q`
at `r`, the escort's entry into or exit from `r`, a loss of accompaniment of `q`, a report of
compliance of `q` for the movement area, and, for the movement area, an exit of `leader` from it,
a withdrawal of `leader`'s movement instruction, or a movement instruction to `leader`. -/
def touches (f : Fact) (q : Party) (r : Place) (leader : Party) : Bool :=
  match f with
  | .enter p pl => (p == q && pl == r) || (p == .escort && pl == r)
  | .clear p pl => (p == q && pl == r) || (p == .escort && pl == r) ||
      (pl == .movement && r == .movement && p == leader)
  | .grant g => (g.party == q && g.place == r) ||
      (g.item == .instruction && g.place == .movement && r == .movement && g.party == leader)
  | .revoke p pl i => (p == q && pl == r) ||
      (i == .instruction && pl == .movement && r == .movement && p == leader)
  | .resolve p pl _ | .dispute p pl _ | .accompany p pl => p == q && pl == r
  | .loseEscort p => p == q
  | .compliance p _ => p == q && r == .movement
  | .radio _ | .trained _ _ | .loseRadio _ | .locate _ => false

/-- The fact `f` is an observation of `q` that can change its status: an entry, a clear, a report
of radio, of training, or of a radio loss, or a determination of position. -/
def Fact.observes (f : Fact) (q : Party) : Bool :=
  match f with
  | .enter p _ | .clear p _ | .radio p | .trained p _ | .loseRadio p | .locate p => p == q
  | _ => false

theorem Cell.eq_of_fields {c d : Cell} (u : d.unresolved = c.unresolved) (o : d.on = c.on)
    (ct : d.contested = c.contested) (t : d.terms = c.terms) (st : d.steady = c.steady)
    (ac : d.accompanied = c.accompanied) (cp : d.complies = c.complies)
    (fo : d.following = c.following) (fr : d.foreign = c.foreign) : d = c := by
  cases d
  cases c
  simp_all

theorem cellStep_frame (a : Airport) (q : Party) (r : Place) (c : Cell) (here : Bool) (f : Fact)
    (v : Verdict) (clean : Bool) (n : touches f q r c.terms.leader = false) :
    cellStep a q r c here f.act v clean = c := by
  apply Cell.eq_of_fields <;>
    simp only [cellStep_unresolved, cellStep_on, cellStep_contested, cellStep_terms,
      cellStep_steady, cellStep_accompanied, cellStep_complies, cellStep_following,
      cellStep_foreign] <;>
    cases f <;> simp only [touches, Fact.act, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at n ⊢ <;> simp <;> grind

theorem statusStep_frame (q : Party) (s : Status) (f : Fact) (n : f.observes q = false) :
    statusStep q s f.act = s := by
  unfold statusStep
  split
  · cases f <;> simp_all [Fact.observes, Fact.act]
  · rfl

/-- After any history, a fact leaves the host's words for the cell of `q` at `r` unchanged unless
`touches` names that cell with the leader that its words name, and the status words of `q`
unchanged unless the fact observes `q`. -/
theorem words_frame (a : Airport) (h : List Fact) (f : Fact) (q : Party) (r : Place) :
    (touches f q r (partyOf ((runWords a h).cell q r).terms.leader) = false →
      (runWords a (f :: h)).cell q r = (runWords a h).cell q r) ∧
    (f.observes q = false → (runWords a (f :: h)).status q = (runWords a h).status q) := by
  rw [runWords, runWords_encode, apply_encode]
  refine ⟨fun n => ?_, fun n => ?_⟩
  · show encodeCell (cellStep _ _ _ _ _ _ _ _) = encodeCell _
    rw [cellStep_frame _ _ _ _ _ _ _ _ (by simpa [encodeBoard, encodeCell, encodeTerms,
      partyOf_word] using n)]
  · show encodeStatus (statusStep _ _ _) = encodeStatus _
    rw [statusStep_frame _ _ _ n]

/-- The host procedure for one fact that makes the calls of (3) and (4) only for the cells and
statuses that `touches` and `Fact.observes` name: the calls of (1) and (2) and the verdict and
clean words as in `WordBoard.apply`; `updateCell` for each cell that the fact touches, where
`touches` reads the leader word of that cell before the fact; and `updateStatus` for each party
that the fact observes.  Every other cell and status keeps its words. -/
def WordBoard.applyTouched (a : Airport) (b : WordBoard) (f : Fact) : WordBoard :=
  let x := encodeAct f.act
  let v := b.verdict (encodeAirport a) x
  let clean := b.clean (encodeAirport a) x
  ⟨fun q r => if touches f q r (partyOf (b.cell q r).terms.leader) then
      (updateCell (encodeAirport a) (partyWord q) (placeWord r) (b.cell q r)
        ((b.status q).present.at r) x v clean).1
    else b.cell q r,
    fun q => if f.observes q then (updateStatus (partyWord q) (b.status q) x).1
      else b.status q⟩

/-- The host's words after a history, newest first, under `WordBoard.applyTouched`. -/
def runTouched (a : Airport) : List Fact → WordBoard
  | [] => WordBoard.empty
  | f :: h => (runTouched a h).applyTouched a f

/-- For every history, the procedure with only the touched keys' calls gives the board words of
the procedure with every key's calls. -/
theorem runTouched_eq (a : Airport) : ∀ h : List Fact, runTouched a h = runWords a h
  | [] => rfl
  | f :: h => by
    rw [runTouched, runTouched_eq a h]
    have fr := words_frame a h f
    show WordBoard.applyTouched a (runWords a h) f =
      (runWords a h).apply (encodeAirport a) (encodeAct f.act)
    unfold WordBoard.applyTouched WordBoard.apply
    dsimp only
    congr 1
    · funext q r
      split
      · rfl
      · next n => exact ((fr q r).1 (Bool.eq_false_iff.mpr n)).symm
    · funext q
      split
      · rfl
      · next n => exact ((fr q .outside).2 (Bool.eq_false_iff.mpr n)).symm

#print axioms verdictCall
#print axioms viewCall
#print axioms proposalCall
#print axioms cellCall
#print axioms statusCall
#print axioms interface
#print axioms behavior
#print axioms series
#print axioms trip_run
#print axioms words_until_clear
#print axioms instruction_words
#print axioms crossing_words
#print axioms words_frame
#print axioms runTouched_eq

end Demos.ATC.Apron
