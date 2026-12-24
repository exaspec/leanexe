module

public import Demos.ATC.CompositeProof
public import Demos.ATC.IssuedProof

@[expose] public section

/-! A worked example of the composite host over the actual ledger calls, with the issued-movement
monitor of `Demos.ATC.Issued` as the release monitor.

The visits are those of `LedgerExport.bindE`: 21 an arrival, 22 a departure, and 23 a tug on runway
A, 31 a departure on runway B, and 41 a vehicle on runway C.  Rule 1 requires that the visit's
runway be open, and rule 2 that the visit's movement have no open duty.  Sources 7 and 9 report the
status of runway A, and each is unknown before its first report.  Both answer rule 1 for the grant
of 21, source 9 answers it for the grants of 22 and 23, and no monitor answers it for 31.  The
issued-movement monitor answers rule 2 for the releases of 21 at periods 3 and 2, of 22 at period
2, and of 41 at period 1.  The policy of 41 requires rule 2 for its grant, and no monitor answers
that key.

The host passes every observation of a visit through the ledger once.  The issued-movement monitor
reads the ledger's observed openings of its visit, which carry no period, and the copies of the
other facts that the host tags with the period that their source assigned.  Each visit's keys start
at period 1, and the host refreshes them at the visit's grant and at each of its observed openings.
No material change occurs.  The keys of 21 are therefore at period 2 after its grant and at period
3 after its observed issue, those of 22 at period 2 after its observed issue, and those of 23, 31,
and 41 at period 1.  Every proposal states its roster complete with no external keys: the host's
information outside the record names no other visit. -/

namespace Demos.ATC.Composite.Cases

open Demos.ATC.Ledger Demos.ATC.Ledger.Words Demos.ATC.Composite Wasm LeanExe.Pipeline

/-- The host's evidence: the copy of a movement fact of a visit, with the period that its source
assigned, and a status report of runway A from a source. -/
inductive Evidence where
  | movement (k : UInt64) (period : Nat) (f : Issued.Fact)
  | status (source : Nat) (closed : Bool)

abbrev Event := Seen Evidence Pair UInt64

/-- The value of the latest status report: unknown before any, failed when it reports a closure,
and met when it reports the runway open. -/
def report : Option Bool → Result
  | none => .unknown
  | some true => .failed
  | some false => .met

/-- The status reports of one source. -/
def source (s : Nat) : Event → Option Bool
  | .evidence (.status s' closed) => if s' = s then some closed else none
  | _ => none

/-- The monitor of a source's latest status report. -/
def latest (s : Nat) : Monitor Event Bool (Option Bool) :=
  ⟨source s, none, fun _ b => some b, report⟩

theorem latest_meaning (s : Nat) : (latest s).Meaning fun h => report h.getLast? :=
  ⟨fun h st => st = h.getLast?, rfl, fun h st e _ => by simp [latest],
    fun h st inv => by rw [inv]; rfl⟩

/-- The issued-movement visit of a ledger key: its movement at point 1 of the runway that `bindE`
gives it, by the aircraft with the key's number, with instructions from position 1. -/
def visit (k : UInt64) : Issued.Visit UInt64 :=
  ⟨k, ⟨⟨⟨⟨(bindE k).runway.1.toNat⟩, ⟨(bindE k).runway.2.toNat⟩⟩, ⟨1⟩⟩, ⟨k.toNat⟩, ⟨1⟩⟩⟩

/-- The events of `v` for the issued-movement monitor: the ledger's observed issues of its key as
issues, its observed entries and occupancies as entries, and the copies of its key's movement facts
at period `p`. -/
def movements (v : Issued.Visit UInt64) (p : Nat) : Event → Option (Issued.Event UInt64)
  | .record ⟨.observe k .issued, _⟩ => if k = v.key then some ⟨v, .issued⟩ else none
  | .record ⟨.observe k .entered, _⟩ | .record ⟨.observe k .occupied, _⟩ =>
    if k = v.key then some ⟨v, .entered⟩ else none
  | .evidence (.movement k q f) => if k = v.key ∧ q = p then some ⟨v, f⟩ else none
  | _ => none

/-- The issued-movement monitor of `v` at period `p`: the flags of `Issued.replay`, met when the
movement has no open duty and pending otherwise. -/
def issued (v : Issued.Visit UInt64) (p : Nat) :
    Monitor Event (Issued.Event UInt64) Issued.Flags :=
  ⟨movements v p, {}, fun s e => if e.visit = v then Issued.next s e.fact else s,
    fun s => if s.unresolved then .pending else .met⟩

theorem issued_meaning (v : Issued.Visit UInt64) (p : Nat) :
    (issued v p).Meaning fun h => if Issued.Open h v then .pending else .met := by
  refine ⟨fun h s => s = Issued.replay v h, rfl, fun h s e inv => ?_, fun h s inv => ?_⟩
  · subst inv
    exact (Issued.replay_concat v h e).symm
  · subst inv
    by_cases o : Issued.Open h v
    · simp [issued, Issued.unresolved_iff.mpr o, o]
    · have : (Issued.replay v h).unresolved = false := by
        simpa using mt Issued.unresolved_iff.mp o
      simp [issued, this, o]

def statusCheck (key : Obligation UInt64 Nat) (s : Nat) : Instance Evidence Pair UInt64 Nat :=
  ⟨key, Bool, Option Bool, latest s, fun h => report h.getLast?, latest_meaning s⟩

def movementCheck (key : Obligation UInt64 Nat) (k : UInt64) (p : Nat) :
    Instance Evidence Pair UInt64 Nat :=
  ⟨key, Issued.Event UInt64, Issued.Flags, issued (visit k) p,
    fun h => if Issued.Open h (visit k) then .pending else .met, issued_meaning (visit k) p⟩

def family : List (Instance Evidence Pair UInt64 Nat) :=
  [statusCheck ⟨21, .grant, 1, 1⟩ 7, statusCheck ⟨21, .grant, 1, 1⟩ 9,
    statusCheck ⟨22, .grant, 1, 1⟩ 9, statusCheck ⟨23, .grant, 1, 1⟩ 9,
    movementCheck ⟨21, .release, 2, 3⟩ 21 3, movementCheck ⟨21, .release, 2, 2⟩ 21 2,
    movementCheck ⟨22, .release, 2, 2⟩ 22 2, movementCheck ⟨41, .release, 2, 1⟩ 41 1]

def grant (k : UInt64) : Inventory UInt64 Nat := ⟨[⟨k, .grant, 1, 1⟩], true⟩

def release (k : UInt64) (p : Nat) : Inventory UInt64 Nat := ⟨[⟨k, .release, 2, p⟩], true⟩

/-- Source 7 reports A closed and source 9 reports it open, so the contradiction refuses 21, and
source 7 then corrects its report.  A missing key, an uncertified inventory, and an empty one
refuse 21, and the two equal answers grant it.  The departure 22 conflicts with 21's grant and is
refused, then observed issued.  The departure 31 on the free runway B is refused because its grant
key has no judgment, though 21's has met judgments.  The vehicle 41 on the free runway C is refused
because its rule-2 grant key has no judgment, though its release key of the same rule and period is
met.
21 is observed issued, clear, and reported.  The copies of the clear and the report carry period 2,
which their source assigned and which is stale, so the release stays pending, and the copies that
the source sends again under period 3 release 21.
22's open duty refuses the tug 23.  22 is observed cancelled, acknowledged, stopped short, and
reported, its release succeeds, and 23 is granted. -/
def steps : List (Console Evidence Nat) :=
  [.evidence (.status 7 true), .evidence (.status 9 false), .propose 21 [] true (grant 21),
    .evidence (.status 7 false),
    .propose 21 [] true ⟨[⟨21, .grant, 1, 1⟩, ⟨21, .grant, 3, 1⟩], true⟩,
    .propose 21 [] true ⟨[⟨21, .grant, 1, 1⟩], false⟩, .propose 21 [] true ⟨[], true⟩,
    .propose 21 [] true (grant 21), .propose 22 [] true (grant 22), .observe 22 .issued,
    .propose 31 [] true (grant 31), .propose 41 [] true ⟨[⟨41, .grant, 2, 1⟩], true⟩,
    .observe 21 .issued, .observe 21 .clear, .evidence (.movement 21 2 .clear),
    .observe 21 .report, .evidence (.movement 21 2 .completionReport),
    .reconcile 21 (release 21 3),
    .evidence (.movement 21 3 .clear), .evidence (.movement 21 3 .completionReport),
    .reconcile 21 (release 21 3), .propose 23 [] true (grant 23),
    .observe 22 .cancel, .evidence (.movement 22 2 .cancel),
    .observe 22 .transmission, .evidence (.movement 22 2 .acknowledge),
    .observe 22 .stopShort, .evidence (.movement 22 2 .stopShort),
    .observe 22 .report, .evidence (.movement 22 2 .stopReport),
    .reconcile 22 (release 22 2), .propose 23 [] true (grant 23)]

/-- The ledger requests of `steps`, with the checks that the judgments give. -/
def requestsC : List (Request Pair UInt64) :=
  [.propose 21 [] true [.inconsistent], .propose 21 [] true [.met, .unknown],
    .propose 21 [] true [.met, .unknown], .propose 21 [] true [.unknown],
    .propose 21 [] true [.met], .propose 22 [] true [.met], .observe 22 .issued,
    .propose 31 [] true [.unknown], .propose 41 [] true [.unknown], .observe 21 .issued,
    .observe 21 .clear, .observe 21 .report, .reconcile 21 [.pending], .reconcile 21 [.met],
    .propose 23 [] true [.met], .observe 22 .cancel, .observe 22 .transmission,
    .observe 22 .stopShort, .observe 22 .report, .reconcile 22 [.met], .propose 23 [] true [.met]]

def codesC : List UInt64 := [15, 14, 14, 14, 2, 6, 1, 14, 14, 1, 1, 1, 13, 3, 7, 1, 1, 1, 1, 3, 2]

/-- The host's state before the step of index `n`. -/
abbrev before (n : Nat) : HostState Evidence := HostState.run bindE family (steps.take n)

abbrev js (n : Nat) : List (Obligation UInt64 Nat × Result) := judgments family (before n).seen

/-- The host's requests carry the checks of `requestsC`, and the specification and the word calls
reply to its history with `codesC`. -/
theorem example_replies :
    (HostState.run bindE family steps).requests = requestsC ∧
      (specReplies bindE ((HostState.run bindE family steps).history bindE)).map Reply.code =
        codesC ∧
      Storage.replies bindE ((HostState.run bindE family steps).history bindE) = codesC := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [storage_replies]
  decide +kernel

/-- The judgments at the requests: a failed and a met answer for 21's grant key under the
contradiction; no judgment for the missing key; the refused proposals' records leave every
judgment unchanged; 22's observed issue makes its release key pending and leaves the checks of 21's
grant unchanged; two equal met answers for 21's grant key at the grant; a met grant key of 21
and no judgment for 31's; a met release key of 41 and no judgment for its grant key of the same rule
and period; and a met stale key and a pending current key for 21's release. -/
theorem example_keys :
    (js 2).count (⟨21, .grant, 1, 1⟩, .met) = 1 ∧ (js 2).count (⟨21, .grant, 1, 1⟩, .failed) = 1 ∧
    ⟨21, .grant, 3, 1⟩ ∉ (js 4).map Prod.fst ∧ js 4 = js 7 ∧
    resolve (js 9) ⟨22, .release, 2, 2⟩ = .met ∧ resolve (js 10) ⟨22, .release, 2, 2⟩ = .pending ∧
    checksFor (grant 21) (js 9) = checksFor (grant 21) (js 10) ∧
    (js 7).count (⟨21, .grant, 1, 1⟩, .met) = 2 ∧
    resolve (js 10) ⟨21, .grant, 1, 1⟩ = .met ∧ ⟨31, .grant, 1, 1⟩ ∉ (js 10).map Prod.fst ∧
    resolve (js 11) ⟨41, .release, 2, 1⟩ = .met ∧ ⟨41, .grant, 2, 1⟩ ∉ (js 11).map Prod.fst ∧
    resolve (js 17) ⟨21, .release, 2, 2⟩ = .met ∧
      resolve (js 17) ⟨21, .release, 2, 3⟩ = .pending := by
  decide +kernel

/-- The actual WebAssembly calls of the run follow `Steps` from empty tables, and `compositeSeries`
gives the criteria of its grants and releases: the grant of 21, its release, the release of 22,
and the grant of 23 meet their inventories under the meanings' judgments, with the ledger's
conditions. -/
theorem example_series (env : HostEnv Unit) (store : Store Unit) :
    Steps compiled.module env store bindE Storage.empty []
        ((HostState.run bindE family steps).history bindE) ∧
      (AllMet (grant 21) (specJudgments family (before 7).seen) ∧
        ¬ Used (labels bindE ((before 7).history bindE)) 21 ∧
        ¬ Active bindE (labels bindE ((before 7).history bindE)) runwayA ∧
        ∀ j, (bindE j).runway = runwayA → ¬ Open (labels bindE ((before 7).history bindE)) j) ∧
      (AllMet (release 21 3) (specJudgments family (before 20).seen) ∧
        Outstanding (labels bindE ((before 20).history bindE)) 21) ∧
      (AllMet (release 22 2) (specJudgments family (before 30).seen) ∧
        Outstanding (labels bindE ((before 30).history bindE)) 22) ∧
      (AllMet (grant 23) (specJudgments family (before 31).seen) ∧
        ¬ Used (labels bindE ((before 31).history bindE)) 23 ∧
        ¬ Active bindE (labels bindE ((before 31).history bindE)) runwayA ∧
        ∀ j, (bindE j).runway = runwayA → ¬ Open (labels bindE ((before 31).history bindE)) j) := by
  have s := compositeSeries Evidence Nat env store bindE family
  refine ⟨(s steps).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, u, -, a, o⟩ := ((s (steps.take 7)).2.2.2.1 21 [] true (grant 21)).mp
      (by decide +kernel)
    exact ⟨e, u, a, o⟩
  · exact ((s (steps.take 20)).2.2.2.2 21 (release 21 3)).mp (by decide +kernel)
  · exact ((s (steps.take 30)).2.2.2.2 22 (release 22 2)).mp (by decide +kernel)
  · obtain ⟨e, u, -, a, o⟩ := ((s (steps.take 31)).2.2.2.1 23 [] true (grant 23)).mp
      (by decide +kernel)
    exact ⟨e, u, a, o⟩

end Demos.ATC.Composite.Cases
