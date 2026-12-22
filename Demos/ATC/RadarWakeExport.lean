module

public import Demos.ATC.RadarWakeVerified
public import Verified.Call

@[expose] public section

/-! The calls of `atcRadarWake.wasm`.  The call theorems state each export's run on every argument
vector.  `Interface` states the module's exports, types, and initial store and the runs of its
calls, `Behavior` the results on arbitrary words, and `Series` the host's calls for a
notification finding over any list of observations.

The module keeps no state between calls, and a call records nothing: each answers a query about
the words that the host passes.  The tables, word codes, and result codes are those of
`Demos/ATC/RadarWakeWords.lean`.  The host binds every call to one ordered pair and supplies its
facts and bounds as the trusted inputs of `Demos/ATC/RadarWakeSpec.lean` state.  For a
notification finding it calls `matchNotice` once for each observed communication at the check,
combines the replies with `||`, and passes the result as the flag of `notice`; when a reply has code
5, the host could not read that observation, and it reports the record as incomplete (the fact word
2 for `complete`, or 3 when its reports of completeness conflict) or stops.  It calls `distance`
with Table 5-5-2 only with bounds taken at a check at which `approach` returns 0 (applies).  No call
reads or returns a time interval or a same-runway spacing, and no reply replaces either. -/

namespace Demos.ATC.RadarWake

open Wasm LeanExe.Pipeline
open Demos.ATC (WakeClass)

/-- Every run of function 47, `cell`, returns `out` and keeps the store. -/
def Celled (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (t l f : UInt64)
    (out : UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 47 store ([t, l, f].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2.1, out.2.2]).map Value.i64).reverse

theorem cellCall (env : HostEnv Unit) (store : Store Unit) (t l f : UInt64) :
    Celled compiled.module env store t l f (cell t l f) := by
  have h := compiled.cell.pure env store (t, l, f)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 48, `distance`, returns `out` and keeps the store. -/
def Measured (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (t l f c lo hi : UInt64)
    (out : UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 48 store ([t, l, f, c, lo, hi].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2.1, out.2.2]).map Value.i64).reverse

theorem distanceCall (env : HostEnv Unit) (store : Store Unit) (t l f c lo hi : UInt64) :
    Measured compiled.module env store t l f c lo hi (distance t l f c lo hi) := by
  have h := compiled.distance.pure env store (t, l, f, c, lo, hi)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 49, `nowgt`, returns `out` and keeps the store. -/
def Nowgted (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (l f c lo hi : UInt64)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 49 store ([l, f, c, lo, hi].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2]).map Value.i64).reverse

theorem nowgtCall (env : HostEnv Unit) (store : Store Unit) (l f c lo hi : UInt64) :
    Nowgted compiled.module env store l f c lo hi (nowgt l f c lo hi) := by
  have h := compiled.nowgt.pure env store (l, f, c, lo, hi)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 50, `approach`, returns `out` and keeps the store. -/
def Approached (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (b s p g o : UInt64)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 50 store ([b, s, p, g, o].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2]).map Value.i64).reverse

theorem approachCall (env : HostEnv Unit) (store : Store Unit) (b s p g o : UInt64) :
    Approached compiled.module env store b s p g o (approach b s p g o) := by
  have h := compiled.approach.pure env store (b, s, p, g, o)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 51, `substitute`, returns `out` and keeps the store. -/
def Substituted (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (c l f m a e b : UInt64)
    (out : FindingsWords × UInt64) : Prop :=
  Runs false env mod 51 store ([c, l, f, m, a, e, b].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

theorem substituteCall (env : HostEnv Unit) (store : Store Unit) (c l f m a e b : UInt64) :
    Substituted compiled.module env store c l f m a e b (substitute c l f m a e b) := by
  have h := compiled.substitute.pure env store (c, l, f, m, a, e, b)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 52, `parallelIE`, returns `out` and keeps the store. -/
def Paralleled (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (l f p g c i b : UInt64)
    (out : UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 52 store ([l, f, p, g, c, i, b].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2.1, out.2.2]).map Value.i64).reverse

theorem parallelIECall (env : HostEnv Unit) (store : Store Unit) (l f p g c i b : UInt64) :
    Paralleled compiled.module env store l f p g c i b (parallelIE l f p g c i b) := by
  have h := compiled.parallelIE.pure env store (l, f, p, g, c, i, b)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 53, `matchNotice`, returns `out` and keeps the store. -/
def Matched (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a v k na nv : UInt64)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 53 store ([a, v, k, na, nv].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2]).map Value.i64).reverse

theorem matchNoticeCall (env : HostEnv Unit) (store : Store Unit) (a v k na nv : UInt64) :
    Matched compiled.module env store a v k na nv (matchNotice a v k na nv) := by
  have h := compiled.matchNotice.pure env store (a, v, k, na, nv)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every run of function 54, `notice`, returns `out` and keeps the store. -/
def Noticed (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (n d o c : UInt64)
    (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 54 store ([n, d, o, c].map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (([out.1, out.2]).map Value.i64).reverse

theorem noticeCall (env : HostEnv Unit) (store : Store Unit) (n d o c : UInt64) :
    Noticed compiled.module env store n d o c (notice n d o c) := by
  have h := compiled.notice.pure env store (n, d, o, c)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "cell", 47), (0, "distance", 48), (0, "nowgt", 49),
    (0, "approach", 50), (0, "substitute", 51), (0, "parallelIE", 52), (0, "matchNotice", 53),
    (0, "notice", 54), (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "cell" = some 47 ∧ mod.findExport "distance" = some 48 ∧
    mod.findExport "nowgt" = some 49 ∧ mod.findExport "approach" = some 50 ∧
    mod.findExport "substitute" = some 51 ∧ mod.findExport "parallelIE" = some 52 ∧
    mod.findExport "matchNotice" = some 53 ∧ mod.findExport "notice" = some 54 ∧
    mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[47]? =
      some ⟨List.replicate 3 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[48]? =
      some ⟨List.replicate 6 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[49]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[50]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[51]? =
      some ⟨List.replicate 7 .i64, List.replicate 7 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[52]? =
      some ⟨List.replicate 7 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[53]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[54]? =
      some ⟨List.replicate 4 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store t l f, Celled mod env store t l f (cell t l f)) ∧
    (∀ env store t l f c lo hi, Measured mod env store t l f c lo hi (distance t l f c lo hi)) ∧
    (∀ env store l f c lo hi, Nowgted mod env store l f c lo hi (nowgt l f c lo hi)) ∧
    (∀ env store b s p g o, Approached mod env store b s p g o (approach b s p g o)) ∧
    (∀ env store c l f m a e b,
      Substituted mod env store c l f m a e b (substitute c l f m a e b)) ∧
    (∀ env store l f p g c i b,
      Paralleled mod env store l f p g c i b (parallelIE l f p g c i b)) ∧
    (∀ env store a v k na nv, Matched mod env store a v k na nv (matchNotice a v k na nv)) ∧
    ∀ env store n d o c, Noticed mod env store n d o c (notice n d o c)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, compiled.validity.shape.start, compiled.initial, cellCall, distanceCall,
    nowgtCall, approachCall, substituteCall, parallelIECall, matchNoticeCall, noticeCall⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Arbitrary words -/

def IsTable (w : UInt64) : Prop := ∃ x, tableWord x = w

def IsCategory (w : UInt64) : Prop := ∃ x, categoryWord x = w

def IsFact (w : UInt64) : Prop := ∃ x, factWord x = w

def IsClause (w : UInt64) : Prop := ∃ x, clauseWord x = w

def IsKind (w : UInt64) : Prop := ∃ x, kindWord x = w

def IsFlag (w : UInt64) : Prop := ∃ b, bit b = w

/-- The reply of `cell`: code 1 or 2 for the first malformed input, with presence and minimum 0,
and otherwise code 0 with presence 1 and the minimum exactly when the table lists it for the
pair, and presence 0 and the minimum word 0 exactly for an empty cell. -/
structure CellRaw (t l f : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop where
  table : out.2.2 = 1 ↔ ¬ IsTable t
  category : out.2.2 = 2 ↔ IsTable t ∧ ¬ (IsCategory l ∧ IsCategory f)
  valid : out.2.2 = 0 ↔ IsTable t ∧ IsCategory l ∧ IsCategory f
  malformed : out.2.2 ≠ 0 → out.1 = 0 ∧ out.2.1 = 0
  source : ∀ t' l' f', tableWord t' = t → categoryWord l' = l → categoryWord f' = f →
    out = (if tableCell t' l' f' == 0 then 0 else 1, tableCell t' l' f', 0) ∧
      (∀ m, (out.1 = 1 ∧ out.2.1.toNat = m) ↔ Minimum t' l' f' m) ∧ (out.1 = 0 ↔ Blank t' l' f')

/-- The reply of `distance`: code 1, 2, or 3 for the first malformed input, with the outcome word
3 and the minimum 0, and otherwise code 0 with the outcome word of `assessDistance` and the cell's
minimum. -/
structure DistanceRaw (t l f c lo hi : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop where
  table : out.2.2 = 1 ↔ ¬ IsTable t
  category : out.2.2 = 2 ↔ IsTable t ∧ ¬ (IsCategory l ∧ IsCategory f)
  fact : out.2.2 = 3 ↔ IsTable t ∧ IsCategory l ∧ IsCategory f ∧ ¬ IsFact c
  valid : out.2.2 = 0 ↔ IsTable t ∧ IsCategory l ∧ IsCategory f ∧ IsFact c
  malformed : out.2.2 ≠ 0 → out.1 = 3 ∧ out.2.1 = 0
  source : ∀ t' l' f' c', tableWord t' = t → categoryWord l' = l → categoryWord f' = f →
    factWord c' = c → out = (distanceWord (assessDistance t' l' f' c' lo hi), tableCell t' l' f', 0)

/-- The reply of a test whose inputs are fact words and other words (`nowgt` and `approach`):
code 3 with the result word 3 unless every fact word is valid, and otherwise code 0 with the word
`value` of the source function. -/
structure FactRaw (facts : List UInt64) (value : UInt64) (out : UInt64 × UInt64) : Prop where
  fact : out.2 = 3 ↔ ¬ ∀ w ∈ facts, IsFact w
  valid : out.2 = 0 ↔ ∀ w ∈ facts, IsFact w
  malformed : out.2 ≠ 0 → out.1 = 3
  source : (∀ w ∈ facts, IsFact w) → out = (value, 0)

/-- The reply of `substitute`: code 4, 2, or 3 for the first malformed input, with every findings
word 3, and otherwise code 0 with the words of the findings. -/
structure SubstituteRaw (c l f m a e b : UInt64) (out : FindingsWords × UInt64) : Prop where
  clause : out.2 = 4 ↔ ¬ IsClause c
  category : out.2 = 2 ↔ IsClause c ∧ ¬ (IsCategory l ∧ IsCategory f)
  fact : out.2 = 3 ↔ IsClause c ∧ IsCategory l ∧ IsCategory f ∧
    ¬ (IsFact m ∧ IsFact a ∧ IsFact e ∧ IsFact b)
  valid : out.2 = 0 ↔ IsClause c ∧ IsCategory l ∧ IsCategory f ∧ IsFact m ∧ IsFact a ∧
    IsFact e ∧ IsFact b
  malformed : out.2 ≠ 0 → out.1 = unknownFindings
  source : ∀ c' l' f' m' a' e' b', clauseWord c' = c → categoryWord l' = l →
    categoryWord f' = f → factWord m' = m → factWord a' = a → factWord e' = e → factWord b' = b →
    out = (encodeFindings (assessSubstitution c' l' f' m' a' e' b'), 0)

/-- The reply of `parallelIE`: code 2 or 3 for the first malformed input, with the grade word 3,
and otherwise code 0 with the grade word of `assessParallel`; the geometry word is always that of
the gap. -/
structure ParallelRaw (l f p g c i b : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop where
  category : out.2.2 = 2 ↔ ¬ (IsCategory l ∧ IsCategory f)
  fact : out.2.2 = 3 ↔ IsCategory l ∧ IsCategory f ∧ ¬ (IsFact p ∧ IsFact c ∧ IsFact i ∧ IsFact b)
  valid : out.2.2 = 0 ↔ IsCategory l ∧ IsCategory f ∧ IsFact p ∧ IsFact c ∧ IsFact i ∧ IsFact b
  malformed : out.2.2 ≠ 0 → out.1 = 3
  geometry : out.2.1 = geometryWord (geometryOf g)
  source : ∀ l' f' p' c' i' b', categoryWord l' = l → categoryWord f' = f → factWord p' = p →
    factWord c' = c → factWord i' = i → factWord b' = b →
      out.1 = gradeWord (assessParallel l' f' p' g c' i' b') ∧ out.2.2 = 0

/-- The reply of `matchNotice`: code 5 with the bit 0 for a malformed kind, and otherwise code 0
with 1 exactly for a specific hold-for-wake notification to the aircraft on the visit. -/
structure MatchRaw (a v k na nv : UInt64) (out : UInt64 × UInt64) : Prop where
  kind : out.2 = 5 ↔ ¬ IsKind k
  valid : out.2 = 0 ↔ IsKind k
  malformed : out.2 ≠ 0 → out.1 = 0
  source : ∀ k', kindWord k' = k → out = (bit (decide (Specific a v ⟨k', na, nv⟩)), 0)

/-- The reply of `notice`: code 3 or 6 for the first malformed input, with the grade word 3, and
otherwise code 0 with the grade word of `assessNotice`. -/
structure NoticeRaw (n d o c : UInt64) (out : UInt64 × UInt64) : Prop where
  fact : out.2 = 3 ↔ ¬ IsFact n ∨ (IsFact n ∧ IsFlag d ∧ ¬ (IsFact o ∧ IsFact c))
  flag : out.2 = 6 ↔ IsFact n ∧ ¬ IsFlag d
  valid : out.2 = 0 ↔ IsFact n ∧ IsFlag d ∧ IsFact o ∧ IsFact c
  malformed : out.2 ≠ 0 → out.1 = 3
  source : ∀ n' d' o' c', factWord n' = n → bit d' = d → factWord o' = o → factWord c' = c →
    out = (gradeWord (assessNotice n' d' o' c'), 0)

theorem isTable_iff {w : UInt64} : IsTable w ↔ tableOk w = true := tableOk_iff.symm
theorem isCategory_iff {w : UInt64} : IsCategory w ↔ categoryOk w = true := categoryOk_iff.symm
theorem isFact_iff {w : UInt64} : IsFact w ↔ factOk w = true := factOk_iff.symm
theorem isClause_iff {w : UInt64} : IsClause w ↔ clauseOk w = true := clauseOk_iff.symm
theorem isKind_iff {w : UInt64} : IsKind w ↔ kindOk w = true := kindOk_iff.symm
theorem isFlag_iff {w : UInt64} : IsFlag w ↔ flagOk w = true := flagOk_iff.symm

theorem cell_raw (t l f : UInt64) : CellRaw t l f (cell t l f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro t' l' f' rfl rfl rfl
    exact ⟨cell_values t' l' f', cell_words t' l' f', cell_words_blank t' l' f'⟩
  all_goals try simp only [isTable_iff, isCategory_iff]
  all_goals unfold cell
  all_goals cases tableOk t <;> cases categoryOk l <;> cases categoryOk f <;> simp

theorem distance_raw (t l f c lo hi : UInt64) :
    DistanceRaw t l f c lo hi (distance t l f c lo hi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro t' l' f' c' rfl rfl rfl rfl
    exact distance_values t' l' f' c' lo hi
  all_goals try simp only [isTable_iff, isCategory_iff, isFact_iff]
  all_goals unfold distance
  all_goals cases tableOk t <;> cases categoryOk l <;> cases categoryOk f <;>
    cases factOk c <;> simp

theorem nowgt_raw (l f c lo hi : UInt64) :
    FactRaw [l, f, c] (distanceWord (assessNowgt (factOf l) (factOf f) (factOf c) lo hi))
      (nowgt l f c lo hi) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    isFact_iff]
  all_goals unfold nowgt
  all_goals cases factOk l <;> cases factOk f <;> cases factOk c <;> simp

theorem approach_raw (b s p g o : UInt64) :
    FactRaw [b, s, p, o]
      (applicabilityWord (assessApproach (factOf b) (factOf s) (factOf p) g (factOf o)))
      (approach b s p g o) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    isFact_iff]
  all_goals unfold approach
  all_goals cases factOk b <;> cases factOk s <;> cases factOk p <;> cases factOk o <;> simp

theorem substitute_raw (c l f m a e b : UInt64) :
    SubstituteRaw c l f m a e b (substitute c l f m a e b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro c' l' f' m' a' e' b' rfl rfl rfl rfl rfl rfl rfl
    exact substitute_values c' l' f' m' a' e' b'
  all_goals try simp only [isClause_iff, isCategory_iff, isFact_iff]
  all_goals unfold substitute
  all_goals cases clauseOk c <;> cases categoryOk l <;> cases categoryOk f <;>
    cases factOk m <;> cases factOk a <;> cases factOk e <;> cases factOk b <;> simp

theorem parallel_raw (l f p g c i b : UInt64) :
    ParallelRaw l f p g c i b (parallelIE l f p g c i b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro l' f' p' c' i' b' rfl rfl rfl rfl rfl rfl
    rw [parallel_values]
    exact ⟨rfl, rfl⟩
  all_goals try simp only [isCategory_iff, isFact_iff]
  all_goals unfold parallelIE
  all_goals cases categoryOk l <;> cases categoryOk f <;> cases factOk p <;> cases factOk c <;>
    cases factOk i <;> cases factOk b <;> simp

theorem match_raw (a v k na nv : UInt64) : MatchRaw a v k na nv (matchNotice a v k na nv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro k' rfl
    have := match_values a v ⟨k', na, nv⟩
    simp only at this
    rw [this]
    congr 2
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp [isSpecific, Specific, and_assoc]
  all_goals try simp only [isKind_iff]
  all_goals unfold matchNotice
  all_goals cases kindOk k <;> simp

theorem notice_raw (n d o c : UInt64) : NoticeRaw n d o c (notice n d o c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro n' d' o' c' rfl rfl rfl rfl
    exact notice_values n' d' o' c'
  all_goals try simp only [isFact_iff, isFlag_iff]
  all_goals unfold notice
  all_goals cases factOk n <;> cases flagOk d <;> cases factOk o <;> cases factOk c <;> simp

/-- Arbitrary words: every call returns results that the `Raw` structures describe. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ t l f, ∃ out, Celled mod env store t l f out ∧ CellRaw t l f out) ∧
    (∀ t l f c lo hi, ∃ out, Measured mod env store t l f c lo hi out ∧
      DistanceRaw t l f c lo hi out) ∧
    (∀ l f c lo hi, ∃ out, Nowgted mod env store l f c lo hi out ∧
      FactRaw [l, f, c] (distanceWord (assessNowgt (factOf l) (factOf f) (factOf c) lo hi)) out) ∧
    (∀ b s p g o, ∃ out, Approached mod env store b s p g o out ∧
      FactRaw [b, s, p, o]
        (applicabilityWord (assessApproach (factOf b) (factOf s) (factOf p) g (factOf o))) out) ∧
    (∀ c l f m a e b, ∃ out, Substituted mod env store c l f m a e b out ∧
      SubstituteRaw c l f m a e b out) ∧
    (∀ l f p g c i b, ∃ out, Paralleled mod env store l f p g c i b out ∧
      ParallelRaw l f p g c i b out) ∧
    (∀ a v k na nv, ∃ out, Matched mod env store a v k na nv out ∧ MatchRaw a v k na nv out) ∧
    ∀ n d o c, ∃ out, Noticed mod env store n d o c out ∧ NoticeRaw n d o c out

theorem behavior : Behavior compiled.module := fun env store =>
  ⟨fun t l f => ⟨_, cellCall env store t l f, cell_raw t l f⟩,
    fun t l f c lo hi => ⟨_, distanceCall env store t l f c lo hi, distance_raw t l f c lo hi⟩,
    fun l f c lo hi => ⟨_, nowgtCall env store l f c lo hi, nowgt_raw l f c lo hi⟩,
    fun b s p g o => ⟨_, approachCall env store b s p g o, approach_raw b s p g o⟩,
    fun c l f m a e b => ⟨_, substituteCall env store c l f m a e b, substitute_raw c l f m a e b⟩,
    fun l f p g c i b => ⟨_, parallelIECall env store l f p g c i b, parallel_raw l f p g c i b⟩,
    fun a v k na nv => ⟨_, matchNoticeCall env store a v k na nv, match_raw a v k na nv⟩,
    fun n d o c => ⟨_, noticeCall env store n d o c, notice_raw n d o c⟩⟩

/-! ## The host's calls for a notification finding -/

/-- The host's calls for the notification finding of the aircraft `a` on the visit `v` with the
observations `obs` at the check: one `matchNotice` call for each observation, which returns 1
exactly for a specific hold-for-wake notification to them, and the `notice` call with the `||` of
those replies, which returns the specification's grade with code 0. -/
def NoticeCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a v : UInt64)
    (obs : List Note) (need opened complete : Fact) : Prop :=
  (∀ n ∈ obs, Matched mod env store a v (kindWord n.kind) n.aircraft n.visit
    (bit (decide (Specific a v n)), 0)) ∧
  Noticed mod env store (factWord need) (foldNotes a v obs) (factWord opened) (factWord complete)
    (gradeWord (assessNotice need (decide (Notified a v obs)) opened complete), 0)

/-- For every aircraft, visit, list of observations, and facts, the host's calls agree with the
specification. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (a v : UInt64) (obs : List Note)
    (need opened complete : Fact), NoticeCalls mod env store a v obs need opened complete

theorem series : Series compiled.module := fun env store a v obs need opened complete => by
  refine ⟨fun n _ => ?_, ?_⟩
  · have u := matchNoticeCall env store a v (kindWord n.kind) n.aircraft n.visit
    have r := (match_raw a v (kindWord n.kind) n.aircraft n.visit).source n.kind rfl
    rw [r] at u
    exact u
  · have u := noticeCall env store (factWord need) (bit (decide (Notified a v obs)))
      (factWord opened) (factWord complete)
    rw [notice_values] at u
    rw [foldNotes_spec]
    exact u

/-! ## The replies against the statements -/

theorem distanceWord_inj {x y : Distance} : distanceWord x = distanceWord y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem applicabilityWord_inj {x y : Applicability} :
    applicabilityWord x = applicabilityWord y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem gradeWord_inj {x y : Grade} : gradeWord x = gradeWord y ↔ x = y := by
  cases x <;> cases y <;> decide

/-- The meaning of each outcome word of a distance test of the cell of `t`, `l`, and `f`. -/
structure DistanceMeaning (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) (w : UInt64) :
    Prop where
  meets : w = 0 ↔ c = .yes ∧ ∃ m, Minimum t l f m ∧ AllMeet m lo hi
  short : w = 1 ↔ c = .yes ∧ ∃ m, Minimum t l f m ∧ AllShort m lo hi
  straddle : w = 2 ↔ c = .yes ∧ ∃ m, Minimum t l f m ∧ Straddles m lo hi
  missing : w = 3 ↔ (∃ m, Minimum t l f m) ∧ (c = .unknown ∨ c = .no)
  inconsistent : w = 4 ↔ (∃ m, Minimum t l f m) ∧ (c = .conflict ∨ c = .yes ∧ hi < lo)
  none : w = 5 ↔ Blank t l f

theorem distance_meaning (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    DistanceMeaning t l f c lo hi
      (distance (tableWord t) (categoryWord l) (categoryWord f) (factWord c) lo hi).1 := by
  rw [distance_values]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : UInt64) = distanceWord .meets from rfl, distanceWord_inj, distance_meets]
  · rw [show (1 : UInt64) = distanceWord .short from rfl, distanceWord_inj, distance_short]
  · rw [show (2 : UInt64) = distanceWord .straddle from rfl, distanceWord_inj, distance_straddle]
  · rw [show (3 : UInt64) = distanceWord .missing from rfl, distanceWord_inj, distance_missing]
  · rw [show (4 : UInt64) = distanceWord .inconsistent from rfl, distanceWord_inj,
      distance_inconsistent]
  · rw [show (5 : UInt64) = distanceWord .none from rfl, distanceWord_inj, distance_none]

/-- The meaning of each outcome word of the NOWGT test. -/
structure NowgtMeaning (leader follower c : Fact) (lo hi : UInt64) (w : UInt64) : Prop where
  meets : w = 0 ↔ Displayed leader follower ∧ c = .yes ∧ AllMeet 10000 lo hi
  short : w = 1 ↔ Displayed leader follower ∧ c = .yes ∧ AllShort 10000 lo hi
  straddle : w = 2 ↔ Displayed leader follower ∧ c = .yes ∧ Straddles 10000 lo hi
  missing : w = 3 ↔ (¬ Displayed leader follower ∧ leader ≠ .conflict ∧ follower ≠ .conflict ∧
      ¬ (leader = .no ∧ follower = .no)) ∨ (Displayed leader follower ∧ (c = .unknown ∨ c = .no))
  inconsistent : w = 4 ↔
    (¬ Displayed leader follower ∧ (leader = .conflict ∨ follower = .conflict)) ∨
      (Displayed leader follower ∧ (c = .conflict ∨ c = .yes ∧ hi < lo))
  none : w = 5 ↔ leader = .no ∧ follower = .no

theorem nowgt_meaning (leader follower c : Fact) (lo hi : UInt64) :
    NowgtMeaning leader follower c lo hi
      (nowgt (factWord leader) (factWord follower) (factWord c) lo hi).1 := by
  rw [nowgt_values]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : UInt64) = distanceWord .meets from rfl, distanceWord_inj, nowgt_meets]
  · rw [show (1 : UInt64) = distanceWord .short from rfl, distanceWord_inj, nowgt_short]
  · rw [show (2 : UInt64) = distanceWord .straddle from rfl, distanceWord_inj, nowgt_straddle]
  · rw [show (3 : UInt64) = distanceWord .missing from rfl, distanceWord_inj, nowgt_missing]
  · rw [show (4 : UInt64) = distanceWord .inconsistent from rfl, distanceWord_inj,
      nowgt_inconsistent]
  · rw [show (5 : UInt64) = distanceWord .none from rfl, distanceWord_inj, nowgt_none]

/-- The meaning of each outcome word of the on-approach test. -/
structure ApproachMeaning (behind same parallel : Fact) (gap : UInt64) (threshold : Fact)
    (w : UInt64) : Prop where
  applies : w = 0 ↔ Settled behind same parallel threshold ∧ behind = .yes ∧
    NearRunway same parallel gap ∧ threshold = .yes
  notApplicable : w = 1 ↔ Settled behind same parallel threshold ∧
    (behind = .no ∨ FarRunway same parallel gap)
  notAtThreshold : w = 2 ↔ Settled behind same parallel threshold ∧ behind = .yes ∧
    NearRunway same parallel gap ∧ threshold = .no
  unknown : w = 3 ↔ Settled behind same parallel threshold ∧
    ¬ (behind = .no ∨ FarRunway same parallel gap) ∧
    ¬ (behind = .yes ∧ NearRunway same parallel gap ∧ (threshold = .yes ∨ threshold = .no))
  inconsistent : w = 4 ↔ ¬ Settled behind same parallel threshold

theorem approach_meaning (behind same parallel : Fact) (gap : UInt64) (threshold : Fact) :
    ApproachMeaning behind same parallel gap threshold
      (approach (factWord behind) (factWord same) (factWord parallel) gap
        (factWord threshold)).1 := by
  rw [approach_values]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : UInt64) = applicabilityWord .applies from rfl, applicabilityWord_inj,
      approach_applies]
  · rw [show (1 : UInt64) = applicabilityWord .notApplicable from rfl, applicabilityWord_inj,
      approach_not_applicable]
  · rw [show (2 : UInt64) = applicabilityWord .notAtThreshold from rfl, applicabilityWord_inj,
      approach_not_at_threshold]
  · rw [show (3 : UInt64) = applicabilityWord .unknown from rfl, applicabilityWord_inj,
      approach_unknown]
  · rw [show (4 : UInt64) = applicabilityWord .inconsistent from rfl, applicabilityWord_inj,
      approach_inconsistent]

/-- The words of a substitution's findings: the clause, the cell, the method, the authorization,
and the timing each by its own condition, and every overall word, met, failed, pending, unknown,
and inconsistent, by its exact condition; the overall word is never out of scope. -/
theorem substitute_meaning (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    let w := (substitute (clauseWord c) (categoryWord l) (categoryWord f) (factWord m)
      (factWord a) (factWord e) (factWord b)).1
    (w.clause = 0 ↔ Substitutable c) ∧ (w.clause = 1 ↔ ¬ Substitutable c) ∧
      (w.cell = 0 ↔ ∃ n, Table551 l f n) ∧ (w.cell = 1 ↔ Blank .directlyBehind l f) ∧
      w.method = gradeWord (factGrade m) ∧ w.authorization = gradeWord (factGrade a) ∧
      w.timing = gradeWord (timingGrade e b) ∧
      (w.overall = 0 ↔ Substitutable c ∧ (∃ n, Table551 l f n) ∧ m = .yes ∧ a = .yes ∧
        e = .yes) ∧
      (w.overall = 1 ↔ ¬ Substitutable c ∨ ¬ (∃ n, Table551 l f n) ∨ m = .no ∨ a = .no ∨
        (e = .no ∧ b = .yes)) ∧
      (w.overall = 2 ↔ Substitutable c ∧ (∃ n, Table551 l f n) ∧ m = .yes ∧ a = .yes ∧
        e = .no ∧ b = .no) ∧
      (w.overall = 3 ↔ Substitutable c ∧ (∃ n, Table551 l f n) ∧ m ≠ .no ∧ a ≠ .no ∧
        ¬ (e = .no ∧ b = .yes) ∧
        ¬ (m = .conflict ∨ a = .conflict ∨ e = .conflict ∨ (e = .no ∧ b = .conflict)) ∧
        (m = .unknown ∨ a = .unknown ∨ e = .unknown ∨ (e = .no ∧ b = .unknown))) ∧
      (w.overall = 4 ↔ Substitutable c ∧ (∃ n, Table551 l f n) ∧ m ≠ .no ∧ a ≠ .no ∧
        ¬ (e = .no ∧ b = .yes) ∧
        (m = .conflict ∨ a = .conflict ∨ e = .conflict ∨ (e = .no ∧ b = .conflict))) ∧
      w.overall ≠ 5 := by
  have hc := substitution_clause c l f m a e b
  have hk := substitution_cell c l f m a e b
  obtain ⟨hm, ha, ht, _⟩ := substitution_findings c l f m a e b
  have blank : Blank .directlyBehind l f ↔ ¬ ∃ n, Table551 l f n := by
    simp only [Blank, Minimum, not_exists]
  simp only [substitute_values, encodeFindings]
  refine ⟨?_, ?_, ?_, ?_, by rw [hm], by rw [ha], by rw [ht], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; by_cases k : Substitutable c <;> simp [k, gradeWord]
  · rw [hc]; by_cases k : Substitutable c <;> simp [k, gradeWord]
  · rw [hk]; by_cases k : ∃ n, Table551 l f n <;> simp [k, gradeWord]
  · rw [hk, blank]; by_cases k : ∃ n, Table551 l f n <;> simp [k, gradeWord]
  · rw [show (0 : UInt64) = gradeWord .met from rfl, gradeWord_inj, substitution_met]
  · rw [show (1 : UInt64) = gradeWord .failed from rfl, gradeWord_inj, substitution_failed]
  · rw [show (2 : UInt64) = gradeWord .pending from rfl, gradeWord_inj, substitution_pending]
  · rw [show (3 : UInt64) = gradeWord .unknown from rfl, gradeWord_inj, substitution_unknown]
  · rw [show (4 : UInt64) = gradeWord .inconsistent from rfl, gradeWord_inj,
      substitution_inconsistent]
  · rw [show (5 : UInt64) = gradeWord .outOfScope from rfl, ne_eq, gradeWord_inj]
    simp only [assessSubstitution]
    by_cases k1 : c.substitutable = true <;> by_cases k2 : (cell551 l f == 0) = true <;>
      cases m <;> cases a <;> cases e <;> cases b <;>
      simp [k1, k2, Grade.worse, factGrade, timingGrade]

/-- The parallel procedure never grades pending: it has no timing. -/
theorem parallel_not_pending (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    assessParallel l f p gap c i b ≠ .pending := by
  unfold assessParallel
  split
  · cases p <;> simp
    split
    · cases c <;> cases i <;> cases b <;> decide
    · simp
  · simp

/-- The parallel procedure: each grade word that it can return under its exact condition. -/
theorem parallel_meaning (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    let w := (parallelIE (categoryWord l) (categoryWord f) (factWord p) gap (factWord c)
      (factWord i) (factWord b)).1
    (w = 0 ↔ l = .E ∧ f = .I ∧ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧ c = .yes ∧
        i = .yes ∧ b = .no) ∧
      (w = 1 ↔ l = .E ∧ f = .I ∧ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧
        (c = .no ∨ i = .no ∨ b = .yes)) ∧
      (w = 3 ↔ l = .E ∧ f = .I ∧
        (p = .unknown ∨ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧
          ¬ (c = .no ∨ i = .no ∨ b = .yes) ∧ ¬ (c = .conflict ∨ i = .conflict ∨ b = .conflict) ∧
          (c = .unknown ∨ i = .unknown ∨ b = .unknown))) ∧
      (w = 4 ↔ l = .E ∧ f = .I ∧
        (p = .conflict ∨ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧
          ¬ (c = .no ∨ i = .no ∨ b = .yes) ∧ (c = .conflict ∨ i = .conflict ∨ b = .conflict))) ∧
      (w = 5 ↔ ¬ (l = .E ∧ f = .I) ∨ p = .no ∨
        (p = .yes ∧ ¬ (700 ≤ gap.toNat ∧ gap.toNat < 2500))) ∧
      w ≠ 2 := by
  simp only [parallel_values]
  rw [show (0 : UInt64) = gradeWord .met from rfl, show (1 : UInt64) = gradeWord .failed from rfl,
    show (3 : UInt64) = gradeWord .unknown from rfl,
    show (4 : UInt64) = gradeWord .inconsistent from rfl,
    show (5 : UInt64) = gradeWord .outOfScope from rfl,
    show (2 : UInt64) = gradeWord .pending from rfl, gradeWord_inj, gradeWord_inj, gradeWord_inj,
    gradeWord_inj, gradeWord_inj, ne_eq, gradeWord_inj, parallel_met, parallel_failed,
    parallel_unknown, parallel_inconsistent, parallel_out]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, parallel_not_pending l f p gap c i b⟩

/-- The meaning of each grade word of the notification finding, for the observations `obs` at
the check as the host folds them. -/
structure NoticeMeaning (a v : UInt64) (obs : List Note) (need o c : Fact) (w : UInt64) : Prop where
  met : w = 0 ↔ need = .yes ∧ Notified a v obs
  failed : w = 1 ↔ need = .yes ∧ ¬ Notified a v obs ∧ o = .no ∧ c = .yes
  pending : w = 2 ↔ need = .yes ∧ ¬ Notified a v obs ∧ o = .yes
  unknown : w = 3 ↔ need = .unknown ∨
    need = .yes ∧ ¬ Notified a v obs ∧ (o = .unknown ∨ o = .no ∧ (c = .no ∨ c = .unknown))
  inconsistent : w = 4 ↔ need = .conflict ∨
    need = .yes ∧ ¬ Notified a v obs ∧ (o = .conflict ∨ o = .no ∧ c = .conflict)
  outOfScope : w = 5 ↔ need = .no

theorem notice_meaning (a v : UInt64) (obs : List Note) (need o c : Fact) :
    NoticeMeaning a v obs need o c
      (notice (factWord need) (foldNotes a v obs) (factWord o) (factWord c)).1 := by
  rw [foldNotes_spec, notice_values]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : UInt64) = gradeWord .met from rfl, gradeWord_inj, notice_met]; simp
  · rw [show (1 : UInt64) = gradeWord .failed from rfl, gradeWord_inj, notice_failed]; simp
  · rw [show (2 : UInt64) = gradeWord .pending from rfl, gradeWord_inj, notice_pending]; simp
  · rw [show (3 : UInt64) = gradeWord .unknown from rfl, gradeWord_inj, notice_unknown]; simp
  · rw [show (4 : UInt64) = gradeWord .inconsistent from rfl, gradeWord_inj, notice_inconsistent]
    simp
  · rw [show (5 : UInt64) = gradeWord .outOfScope from rfl, gradeWord_inj, notice_out]

#print axioms cellCall
#print axioms interface
#print axioms behavior
#print axioms series
#print axioms distance_meaning
#print axioms nowgt_meaning
#print axioms approach_meaning
#print axioms substitute_meaning
#print axioms parallel_meaning
#print axioms parallel_not_pending
#print axioms notice_meaning
#print axioms cell_minimum
#print axioms cell_blank
#print axioms minimum_unique
#print axioms approach_dominates
#print axioms approach_changes
#print axioms reversed_empty
#print axioms compare_meets
#print axioms compare_short
#print axioms compare_straddle
#print axioms compare_reversed
#print axioms straddle_witnesses
#print axioms distance_none
#print axioms distance_meets
#print axioms distance_short
#print axioms distance_straddle
#print axioms distance_missing
#print axioms distance_inconsistent
#print axioms nowgt_none
#print axioms nowgt_missing
#print axioms nowgt_inconsistent
#print axioms nowgt_meets
#print axioms nowgt_short
#print axioms nowgt_straddle
#print axioms approach_inconsistent
#print axioms approach_not_applicable
#print axioms approach_not_at_threshold
#print axioms Grade.worse_rank
#print axioms substitution_findings
#print axioms timing_unknown
#print axioms timing_inconsistent
#print axioms parallel_failed
#print axioms parallel_unknown
#print axioms parallel_inconsistent
#print axioms Cases.straddle_example
#print axioms approach_applies
#print axioms approach_unknown
#print axioms substitution_clause
#print axioms substitution_cell
#print axioms substitution_met
#print axioms substitution_failed
#print axioms substitution_pending
#print axioms substitution_unknown
#print axioms substitution_inconsistent
#print axioms timing_met
#print axioms timing_failed
#print axioms timing_pending
#print axioms geometry_single
#print axioms geometry_procedure
#print axioms geometry_wide
#print axioms parallel_met
#print axioms parallel_out
#print axioms notified_iff
#print axioms notice_met
#print axioms notice_pending
#print axioms notice_failed
#print axioms notice_unknown
#print axioms notice_inconsistent
#print axioms notice_out
#print axioms notice_extend
#print axioms cell_words
#print axioms cell_words_blank
#print axioms foldNotes_spec
#print axioms Cases.table551_cells
#print axioms Cases.table552_cells
#print axioms Cases.relations
#print axioms Cases.boundary
#print axioms Cases.empty_cell
#print axioms Cases.tables_differ
#print axioms Cases.nowgt_cases
#print axioms Cases.approach_cases
#print axioms Cases.substitution_cases
#print axioms Cases.parallel_cases
#print axioms Cases.notification_cases

end Demos.ATC.RadarWake
