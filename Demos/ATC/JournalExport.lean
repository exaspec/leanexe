module

public import Demos.ATC.JournalVerified
public import Demos.ATC.JournalProof
public import Verified.Call

@[expose] public section

/-! The exports of `atcJournal.wasm`: function 5, `feed`, takes the state word, the reference
token, and the candidate token and returns the next state word and a code, and function 4,
`verdict`, takes a state word and returns its code.  Both calls keep the store.

A comparison starts from the state word 0, calls `feed` once for each pair of tokens of
`streams`, passing the state word that each call returns to the next, and calls `verdict` on the
last state word, which returns the same code as the last call of `feed`.  The codes are those of
`Demos/ATC/Journal.lean`: 0 invalid, 1 incomplete, 2 differ, and 3 agree.

The theorems carry no premise on the host.  `compare_calls` and `Compare` describe the calls of
a host that meets the assumptions of `Demos/ATC/JournalSpec.lean`: it holds the reference
independently of the candidate, encodes both with one injective encoding, and passes the pairs
of `streams` in order, intact, one call at a time, from the state word 0.  Such a host never
receives code 0, so code 0 means that the pairs or the state word were not those of two records.
A comparison of records `r` and `c` takes one call of `feed` for each token of the longer
encoding, `max (encode r).length (encode c).length` calls (`streams_length`, `encode_length`),
and each call runs functions without loops or recursion on a state of at most 32.  No theorem
measures the cost of a call. -/

namespace Demos.ATC.Journal

open Wasm LeanExe.Pipeline

/-- The state word that the specification gives a list of pairs: 32 when either stream is not a
prefix of a complete stream, and otherwise the phase of each stream and the mismatch bit. -/
def Word (ps : List (UInt64 × UInt64)) : UInt64 :=
  if Extendable (ps.map Prod.fst) ∧ Extendable (ps.map Prod.snd) then
    prefixPhase (ps.map Prod.fst) + 4 * prefixPhase (ps.map Prod.snd) +
      (if ps.map Prod.fst = ps.map Prod.snd then 0 else 16)
  else 32

/-- The code that the specification gives a list of pairs: 0 when either stream is not a prefix
of a complete stream, 2 when the streams differ, 3 when both are complete and equal, and 1
otherwise. -/
def Code (ps : List (UInt64 × UInt64)) : UInt64 :=
  if ¬ (Extendable (ps.map Prod.fst) ∧ Extendable (ps.map Prod.snd)) then 0
  else if ps.map Prod.fst ≠ ps.map Prod.snd then 2
  else if Complete (ps.map Prod.fst) ∧ Complete (ps.map Prod.snd) then 3
  else 1

theorem run_word (ps : List (UInt64 × UInt64)) : run ps = Word ps := run_meaning ps

theorem verdict_code (ps : List (UInt64 × UInt64)) : verdict (run ps) = Code ps :=
  verdict_meaning ps

/-- The three argument words of `feed` in host order. -/
def feedArguments (s ref cand : UInt64) : List Value := [s, ref, cand].map Value.i64

/-- The two result words of `feed` in host order: the next state word and the code. -/
def feedResults (out : UInt64 × UInt64) : List Value := [out.1, out.2].map Value.i64

/-- Every run of function 5 on the arguments returns `out` and keeps the store. -/
def FeedReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (s ref cand : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 5 store (feedArguments s ref cand).reverse fun final vs =>
    final = store ∧ vs = (feedResults out).reverse

/-- Every run of function 4 on the state word returns `code` and keeps the store. -/
def VerdictReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (s code : UInt64) : Prop :=
  Runs false env mod 4 store [.i64 s] fun final vs => final = store ∧ vs = [.i64 code]

theorem feed_call (env : HostEnv Unit) (store : Store Unit) (s ref cand : UInt64) :
    FeedReturned compiled.module env store s ref cand (feed s ref cand) := by
  have h := compiled.feed.pure env store (s, ref, cand)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem verdict_call (env : HostEnv Unit) (store : Store Unit) (s : UInt64) :
    VerdictReturned compiled.module env store s (verdict s) := by
  have h := compiled.verdict.pure env store s
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem not_reachable {s : UInt64} (h : ¬ ∃ ps, Word ps = s) : reachable s = false := by
  cases e : reachable s
  · rfl
  · obtain ⟨ps, hp, _⟩ := (reachable_iff s).mp e
    exact absurd ⟨ps, by rw [← run_word]; exact hp⟩ h

/-- Every word input of both exports.  A call of `feed` returns a state word of at most 32 and a
code of at most 3, and a call of `verdict` on the returned state word returns the same code.  For
a state word that is the specification's word of some list of pairs, `feed` returns the
specification's word and code of that list followed by the call's pair.  For any other state
word, or a token above 258, `feed` returns the invalid state 32 with code 0.  A call of `verdict`
returns the specification's code of every list of pairs whose word it receives, and 0 for any
other word. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ s ref cand, ∃ out, FeedReturned mod env store s ref cand out ∧
      out.1 ≤ 32 ∧ out.2 ≤ 3 ∧ VerdictReturned mod env store out.1 out.2 ∧
      ((¬ ∃ ps, Word ps = s) ∨ 258 < ref ∨ 258 < cand → out = (32, 0)) ∧
      ∀ ps, Word ps = s →
        out = (Word (ps ++ [(ref, cand)]), Code (ps ++ [(ref, cand)]))) ∧
    (∀ s, ∃ code, VerdictReturned mod env store s code ∧ code ≤ 3 ∧
      ((¬ ∃ ps, Word ps = s) → code = 0) ∧ ∀ ps, Word ps = s → code = Code ps)

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun s ref cand => ⟨feed s ref cand, feed_call env store s ref cand, feed_le _ _ _, ?_,
    ?_, ?_, fun ps hp => ?_⟩, fun s => ⟨verdict s, verdict_call env store s,
    verdict_le s, fun h => (verdict_zero s).mpr (not_reachable h), fun ps hp => ?_⟩⟩
  · rw [feed_code]
    exact verdict_le _
  · rw [feed_code]
    exact verdict_call env store _
  · rintro (h | h)
    · exact feed_state (not_reachable h) ref cand
    · exact feed_token s h
  · rw [← run_word] at hp
    subst hp
    rw [← run_word, ← verdict_code, run_snoc]
    exact Prod.ext rfl (feed_code _ _ _)
  · rw [← run_word] at hp
    subst hp
    exact verdict_code ps

/-- A host passes the state word that one call of `feed` returns to the next call, one call for
each pair.  Each call keeps the store. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    UInt64 → List (UInt64 × UInt64) → UInt64 → List (UInt64 × UInt64) → Prop
  | s, [], last, outs => last = s ∧ outs = []
  | s, p :: ps, last, outs =>
    ∃ out rest, outs = out :: rest ∧ FeedReturned mod env store s p.1 p.2 out ∧
      Calls mod env store out.1 ps last rest

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (s : UInt64)
    (ps : List (UInt64 × UInt64)) :
    Calls compiled.module env store s ps (ps.foldl (fun s p => (feed s p.1 p.2).1) s)
      (outputsFrom s ps) := by
  induction ps generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih => exact ⟨_, _, rfl, feed_call env store s p.1 p.2, ih _⟩

/-- Every series of calls of `feed` from the state word 0, of any length and with any words, and
then a call of `verdict` on the last state word.  The calls of `feed` return `outputs`, call `n`
returns the specification's word and code of the first `n + 1` pairs, and the call of `verdict`
returns the specification's code of all pairs. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ps : List (UInt64 × UInt64)),
    Calls mod env store 0 ps (Word ps) (outputs ps) ∧
      VerdictReturned mod env store (Word ps) (Code ps) ∧
      ∀ (n : Nat) (lt : n < ps.length),
        (outputs ps)[n]'(by rw [outputs_length]; exact lt) =
          (Word (ps.take (n + 1)), Code (ps.take (n + 1)))

theorem series_calls : Series compiled.module := by
  intro env store ps
  refine ⟨?_, ?_, fun n lt => ?_⟩
  · rw [← run_word]
    exact calls_from env store 0 ps
  · rw [← run_word, ← verdict_code]
    exact verdict_call env store _
  · rw [outputs_get _ _ lt, verdict_code, run_word]

/-- A mismatch persists in the specification's codes: after code 2, every longer list of pairs
has code 2, or 0 once either stream is no longer a prefix of a complete stream. -/
theorem code_persists {ps : List (UInt64 × UInt64)} (h : Code ps = 2)
    (qs : List (UInt64 × UInt64)) : Code (ps ++ qs) = 2 ∨ Code (ps ++ qs) = 0 := by
  rw [← verdict_code] at h ⊢
  exact differ_persists h qs

/-- The pairs of a comparison never have code 0 after any number of pairs. -/
theorem streams_code (r c : Record) (k : Nat) : verdict (run ((streams r c).take k)) ≠ 0 := by
  have valid : Extendable (((streams r c).take k).map Prod.fst) ∧
      Extendable (((streams r c).take k).map Prod.snd) := by
    rw [List.map_take, List.map_take, streams_fst, streams_snd]
    exact ⟨⟨_, by rw [List.take_append_drop]; exact padTo_complete _ r⟩,
      ⟨_, by rw [List.take_append_drop]; exact padTo_complete _ c⟩⟩
  rw [verdict_meaning, ite_eq_right (fun h => h valid)]
  split
  · decide
  · split <;> decide

/-- A comparison of two arbitrary records through the module's calls: `feed` on each pair of
`streams` from the state word 0, then `verdict` on the last state word.  The call of `verdict`
and the last call of `feed` return 3 exactly when the configurations and the lists of events
agree, and 2 otherwise.  No call returns 0, and after a call returns 2 every later call returns
2.  No earlier call returns 3: call `n` returns 3 exactly when the records agree and it is the
last call, and before the end of the reference record agreeing records give 1.  The pairs
determine both records. -/
theorem compare_calls (env : HostEnv Unit) (store : Store Unit) (r c : Record) :
    Calls compiled.module env store 0 (streams r c) (run (streams r c)) (outputs (streams r c)) ∧
      VerdictReturned compiled.module env store (run (streams r c)) (compareRecords r c) ∧
      (outputs (streams r c)).getLast? = some (run (streams r c), compareRecords r c) ∧
      (compareRecords r c = 3 ↔ r.config = c.config ∧ r.events = c.events) ∧
      (compareRecords r c = 2 ↔ ¬ (r.config = c.config ∧ r.events = c.events)) ∧
      (∀ (n : Nat) (lt : n < (streams r c).length),
        ((outputs (streams r c))[n]'(by rw [outputs_length]; exact lt)).2 ≠ 0) ∧
      (∀ (n m : Nat) (le : n ≤ m) (lt : m < (streams r c).length),
        ((outputs (streams r c))[n]'(by rw [outputs_length]; omega)).2 = 2 →
          ((outputs (streams r c))[m]'(by rw [outputs_length]; exact lt)).2 = 2) ∧
      (∀ (n : Nat) (lt : n < (streams r c).length),
        ((outputs (streams r c))[n]'(by rw [outputs_length]; exact lt)).2 = 3 ↔
          Agree r c ∧ n + 1 = (streams r c).length) ∧
      (Agree r c → ∀ (n : Nat) (lt : n + 1 < (streams r c).length),
        ((outputs (streams r c))[n]'(by rw [outputs_length]; omega)).2 = 1) ∧
      (∀ r' c', streams r' c' = streams r c → r' = r ∧ c' = c) := by
  refine ⟨calls_from env store 0 _, verdict_call env store _, last_output r c, compare_iff r c,
    ?_, fun n lt => ?_, fun n m le lt h => ?_, fun n lt => ?_, fun agree n lt => ?_,
    fun r' c' h => streams_inj h⟩
  · rw [← compare_iff, compare_eq]
    by_cases e : r = c <;> simp [e]
  · rw [outputs_get _ _ lt]
    exact streams_code r c _
  · rw [outputs_get _ _ (by omega)] at h
    rw [outputs_get _ _ lt]
    have eq : (streams r c).take (m + 1) =
        (streams r c).take (n + 1) ++ ((streams r c).take (m + 1)).drop (n + 1) := by
      conv => lhs; rw [← List.take_append_drop (n + 1) ((streams r c).take (m + 1))]
      rw [List.take_take]
      congr 2
      omega
    rcases differ_persists h (((streams r c).take (m + 1)).drop (n + 1)) with e | e
    · rw [eq]
      exact e
    · exact absurd (by rw [eq]; exact e) (streams_code r c (m + 1))
  · rw [outputs_get _ _ lt, verdict_prefix]
    constructor
    · rintro ⟨agree, len⟩
      refine ⟨agree, ?_⟩
      have e : r = c := agree
      subst e
      rw [streams_length, Nat.max_self] at lt ⊢
      omega
    · rintro ⟨agree, len⟩
      refine ⟨agree, ?_⟩
      have e : r = c := agree
      subst e
      rw [streams_length, Nat.max_self] at len
      omega
  · rw [outputs_get _ _ (by omega)]
    apply prefix_incomplete agree
    have e : r = c := agree
    subst e
    rw [streams_length, Nat.max_self] at lt
    exact lt

/-- Every comparison of two records through a module's calls: `feed` on each pair of `streams`
from the state word 0 returns one output for each pair, and `verdict` on the last state word
returns the code of the last output.  That code is 3 exactly when the configurations and the
lists of events agree, and 2 otherwise.  No output's code is 0, code 2 stays 2 at every later
output, an output's code is 3 exactly when the records agree and it is the last output, and
agreeing records give 1 at every earlier output. -/
def Compare (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (r c : Record), ∃ last outs code,
    Calls mod env store 0 (streams r c) last outs ∧ VerdictReturned mod env store last code ∧
    outs.length = (streams r c).length ∧ outs.getLast?.map Prod.snd = some code ∧
    (code = 3 ↔ r.config = c.config ∧ r.events = c.events) ∧
    (code = 2 ↔ ¬ (r.config = c.config ∧ r.events = c.events)) ∧
    (∀ (n : Nat) (lt : n < outs.length), outs[n].2 ≠ 0) ∧
    (∀ (n m : Nat) (le : n ≤ m) (lt : m < outs.length),
      (outs[n]'(by omega)).2 = 2 → outs[m].2 = 2) ∧
    (∀ (n : Nat) (lt : n < outs.length), outs[n].2 = 3 ↔ Agree r c ∧ n + 1 = outs.length) ∧
    (Agree r c → ∀ (n : Nat) (lt : n + 1 < outs.length), (outs[n]'(by omega)).2 = 1)

theorem compare_module : Compare compiled.module := by
  intro env store r c
  obtain ⟨calls, fin, last, iff₃, iff₂, nonzero, persists, three, one, -⟩ :=
    compare_calls env store r c
  have len := outputs_length (streams r c)
  refine ⟨_, _, _, calls, fin, len, by rw [last]; rfl, iff₃, iff₂,
    fun n lt => nonzero n (by omega), fun n m le lt => persists n m le (by omega),
    fun n lt => ?_, fun agree n lt => one agree n (by omega)⟩
  rw [len]
  exact three n (by omega)

/-- One record of a configuration and one empty event. -/
def small : Record := ⟨[7], [[]]⟩

/-- Nonvacuous runs: the module's calls compare `small` with itself, with codes 1, 1, 1, and 3,
and with the record without the event, with codes 1, 1, 2, and 2; the verdict calls return 3
and 2. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    Calls compiled.module env store 0 (streams small small) (run (streams small small))
        [(10, 1), (5, 1), (5, 1), (15, 3)] ∧
      VerdictReturned compiled.module env store (run (streams small small)) 3 ∧
      Calls compiled.module env store 0 (streams small ⟨[7], []⟩)
        (run (streams small ⟨[7], []⟩)) [(10, 1), (5, 1), (29, 2), (31, 2)] ∧
      VerdictReturned compiled.module env store (run (streams small ⟨[7], []⟩)) 2 := by
  have e₁ : outputs (streams small small) = [(10, 1), (5, 1), (5, 1), (15, 3)] := by
    decide +kernel
  have e₂ : outputs (streams small ⟨[7], []⟩) = [(10, 1), (5, 1), (29, 2), (31, 2)] := by
    decide +kernel
  have v₁ : compareRecords small small = 3 := by decide +kernel
  have v₂ : compareRecords small ⟨[7], []⟩ = 2 := by decide +kernel
  obtain ⟨c₁, r₁, -⟩ := compare_calls env store small small
  obtain ⟨c₂, r₂, -⟩ := compare_calls env store small ⟨[7], []⟩
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [v₁] at r₁
  rw [v₂] at r₂
  exact ⟨c₁, r₁, c₂, r₂⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "verdict", 4), (0, "feed", 5),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "feed" = some 5 ∧ mod.findExport "verdict" = some 4 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? = some ⟨[.i64], [.i64]⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store s ref cand, FeedReturned mod env store s ref cand (feed s ref cand)) ∧
    ∀ env store s, VerdictReturned mod env store s (verdict s)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, feed_call, verdict_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms feed_call
#print axioms verdict_call
#print axioms behavior
#print axioms series_calls
#print axioms compare_calls
#print axioms compare_module
#print axioms nonvacuous_runs
#print axioms interface

end Demos.ATC.Journal
