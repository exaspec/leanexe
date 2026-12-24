module

public import Demos.ATC.ArrivalDutyVerified
public import Demos.ATC.ArrivalDutyProof
public import Verified.Call

@[expose] public section

/-! Calls of the compiled arrival duties, `atcArrivalDuty.wasm`.

| Export | Entry | Arguments | Results |
|---|---|---|---|
| `trigger` | 14 | trigger, follower, leader, a, b, c | applicability |
| `advisory` | 17 | applicability, to follower, about leader, caution, position, altitude, direction, altitude known, complete, closed | caution, position, altitude, direction |
| `separation` | 23 | applies, radar, closed, follower, leader, timed, lo, hi | radar method, interval method, duty |
| `visual` | 24 | applies, instructions, advisories, complete, closed | instructions, advisories |
| `wind` | 27 | military, kind, addressed, runway, direction, velocity, calm, calm counts, complete | runway, direction, velocity |
| `assist` | 29 | withholding, extent, provided, closed, violation | assistance |

Every export keeps the store and returns its Lean function's value on every word (`Interface`).
`Behavior` states the answers on arbitrary words: every result is 0 when some word is malformed,
and otherwise every result is nonzero and the code of the specification's judgment of the decoded
facts.  `TriggerAdvisory` composes the real call of `trigger` with the real call of `advisory` on
its reply.  The host's evidence lies outside the theorems, as the documentation of
`Demos.ATC.ArrivalDuty` lists. -/

namespace Demos.ATC.ArrivalDuty.Words

open Wasm LeanExe.Pipeline Demos.ATC.ArrivalDuty

/-- Every run of entry `entry` with the arguments `args` keeps the store and returns `out`. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (entry : Nat)
    (args out : List UInt64) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (out.map Value.i64).reverse

/-- Every run of entry `entry` keeps the store and returns the words of a value that meets `P`. -/
def Answers {α : Type} (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (entry : Nat) (args : List UInt64) (words : α → List UInt64) (P : α → Prop) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ out, vs = ((words out).map Value.i64).reverse ∧ P out

theorem answers_of {α : Type} {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit}
    {entry : Nat} {args : List UInt64} {words : α → List UInt64} {out : α} {P : α → Prop}
    (ran : Returned mod env store entry args (words out)) (hp : P out) :
    Answers mod env store entry args words P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, out, hv, hp⟩

def One.words (o : UInt64) : List UInt64 := [o]
def Two.words (o : UInt64 × UInt64) : List UInt64 := [o.1, o.2]
def Three.words (o : UInt64 × UInt64 × UInt64) : List UInt64 := [o.1, o.2.1, o.2.2]
def Four.words (o : UInt64 × UInt64 × UInt64 × UInt64) : List UInt64 :=
  [o.1, o.2.1, o.2.2.1, o.2.2.2]

theorem trigger_call (env : HostEnv Unit) (store : Store Unit) (t f l a b c : UInt64) :
    Returned compiled.module env store 14 [t, f, l, a, b, c] (One.words (trigger t f l a b c)) := by
  have h := compiled.trigger.pure env store (t, f, l, a, b, c)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem advisory_call (env : HostEnv Unit) (store : Store Unit)
    (app fol ab caution position altitude direction known complete closed : UInt64) :
    Returned compiled.module env store 17
      [app, fol, ab, caution, position, altitude, direction, known, complete, closed]
      (Four.words (advisory app fol ab caution position altitude direction known complete
        closed)) := by
  have h := compiled.advisory.pure env store
    (app, fol, ab, caution, position, altitude, direction, known, complete, closed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem separation_call (env : HostEnv Unit) (store : Store Unit)
    (applies radar closed f l timed lo hi : UInt64) :
    Returned compiled.module env store 23 [applies, radar, closed, f, l, timed, lo, hi]
      (Three.words (separation applies radar closed f l timed lo hi)) := by
  have h := compiled.separation.pure env store (applies, radar, closed, f, l, timed, lo, hi)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem visual_call (env : HostEnv Unit) (store : Store Unit)
    (applies instructions advisories complete closed : UInt64) :
    Returned compiled.module env store 24 [applies, instructions, advisories, complete, closed]
      (Two.words (visual applies instructions advisories complete closed)) := by
  have h := compiled.visual.pure env store (applies, instructions, advisories, complete, closed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem wind_call (env : HostEnv Unit) (store : Store Unit)
    (military kind addressed runway direction velocity calm counts complete : UInt64) :
    Returned compiled.module env store 27
      [military, kind, addressed, runway, direction, velocity, calm, counts, complete]
      (Three.words (wind military kind addressed runway direction velocity calm counts
        complete)) := by
  have h := compiled.wind.pure env store
    (military, kind, addressed, runway, direction, velocity, calm, counts, complete)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem assist_call (env : HostEnv Unit) (store : Store Unit)
    (withholding extent provided closed violation : UInt64) :
    Returned compiled.module env store 29 [withholding, extent, provided, closed, violation]
      (One.words (assist withholding extent provided closed violation)) := by
  have h := compiled.assist.pure env store (withholding, extent, provided, closed, violation)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! ## Valid calls answer nonzero codes -/

theorem comm_ne (r d c l : UInt64) : comm r d c l ≠ 0 := by
  unfold comm
  repeat' split
  all_goals decide

theorem radarW_ne (a r l : UInt64) : radarW a r l ≠ 0 := by
  unfold radarW
  repeat' split
  all_goals decide

theorem ivW_ne (req timed lo hi : UInt64) : ivW req timed lo hi ≠ 0 := by
  unfold ivW
  repeat' split
  all_goals decide

theorem intervalW_ne (a : UInt64) {iv : UInt64} (h : iv ≠ 0) : intervalW a iv ≠ 0 := by
  unfold intervalW
  repeat' split
  all_goals first | decide | exact h

theorem dutyW_ne (a r l iv : UInt64) : dutyW a r l iv ≠ 0 := by
  unfold dutyW
  repeat' split
  all_goals decide

theorem assistW_ne (w e p l : UInt64) : assistW w e p l ≠ 0 := by
  unfold assistW
  repeat' split
  all_goals decide

theorem appCode_ne (x : UInt64) : appCode x ≠ 0 := by
  unfold appCode
  repeat' split
  all_goals decide

/-- Arbitrary words.  Every result is 0 when some word is malformed; otherwise every result is
nonzero and the code of the specification's judgment of the decoded facts. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ t f l a b c, Answers mod env store 14 [t, f, l, a, b, c] One.words fun out =>
      (triggerOk t f l a b c = false → out = 0) ∧
      (triggerOk t f l a b c = true → out ≠ 0 ∧
        ∀ j, out = j.code ↔ Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) j)) ∧
    (∀ app fol ab caution position altitude direction known complete closed,
      Answers mod env store 17
        [app, fol, ab, caution, position, altitude, direction, known, complete, closed]
        Four.words fun out =>
        (advisoryOk app fol ab caution position altitude direction known complete closed =
          false → out = (0, 0, 0, 0)) ∧
        (advisoryOk app fol ab caution position altitude direction known complete closed =
          true → (∀ w ∈ Four.words out, w ≠ 0) ∧ ∀ j : Judgment,
          let m := advisoryOf fol ab caution position altitude direction known complete closed
          let a := (Judgment.ofCode app).fact
          (out.1 = j.code ↔ m.Caution a j) ∧ (out.2.1 = j.code ↔ m.Position a j) ∧
            (out.2.2.1 = j.code ↔ m.Altitude a j) ∧ (out.2.2.2 = j.code ↔ m.Direction a j))) ∧
    (∀ applies radar closed f l timed lo hi,
      Answers mod env store 23 [applies, radar, closed, f, l, timed, lo, hi] Three.words
        fun out =>
        (separationOk applies radar closed f l timed lo hi = false → out = (0, 0, 0)) ∧
        (separationOk applies radar closed f l timed lo hi = true →
          (∀ w ∈ Three.words out, w ≠ 0) ∧ ∀ j : Judgment,
          let s := separationOf applies radar closed f l timed lo hi
          (out.1 = j.code ↔ s.Radar j) ∧ (out.2.1 = j.code ↔ s.Interval j) ∧
            (out.2.2 = j.code ↔ s.Duty j))) ∧
    (∀ applies instructions advisories complete closed,
      Answers mod env store 24 [applies, instructions, advisories, complete, closed] Two.words
        fun out =>
        (¬(applies ≤ 3 ∧ instructions ≤ 3 ∧ advisories ≤ 3 ∧ complete ≤ 3 ∧ closed ≤ 3) →
          out = (0, 0)) ∧
        ((applies ≤ 3 ∧ instructions ≤ 3 ∧ advisories ≤ 3 ∧ complete ≤ 3 ∧ closed ≤ 3) →
          (∀ w ∈ Two.words out, w ≠ 0) ∧ ∀ j : Judgment,
          let v := visualOf applies instructions advisories complete closed
          (out.1 = j.code ↔ v.Instructions j) ∧ (out.2 = j.code ↔ v.Advisories j))) ∧
    (∀ military kind addressed runway direction velocity calm counts complete,
      Answers mod env store 27
        [military, kind, addressed, runway, direction, velocity, calm, counts, complete]
        Three.words fun out =>
        (windOk military kind addressed runway direction velocity calm counts complete = false →
          out = (0, 0, 0)) ∧
        (windOk military kind addressed runway direction velocity calm counts complete = true →
          (∀ w ∈ Three.words out, w ≠ 0) ∧ ∀ j : Judgment,
          let w := windOf military kind addressed runway direction velocity calm counts complete
          (out.1 = j.code ↔ w.Runway j) ∧ (out.2.1 = j.code ↔ w.Direction j) ∧
            (out.2.2 = j.code ↔ w.Velocity j))) ∧
    (∀ withholding extent provided closed violation,
      Answers mod env store 29 [withholding, extent, provided, closed, violation] One.words
        fun out =>
        (¬(withholding ≤ 3 ∧ extent ≤ 3 ∧ provided ≤ 3 ∧ closed ≤ 3 ∧ violation ≤ 3) →
          out = 0) ∧
        ((withholding ≤ 3 ∧ extent ≤ 3 ∧ provided ≤ 3 ∧ closed ≤ 3 ∧ violation ≤ 3) →
          out ≠ 0 ∧ ∀ j : Judgment,
            out = j.code ↔ (assistOf withholding extent provided closed violation).Duty j))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun t f l a b c => answers_of (trigger_call env store t f l a b c) ?_,
    fun app fol ab caution position altitude direction known complete closed =>
      answers_of (advisory_call env store app fol ab caution position altitude direction known
        complete closed) ?_,
    fun applies radar closed f l timed lo hi =>
      answers_of (separation_call env store applies radar closed f l timed lo hi) ?_,
    fun applies instructions advisories complete closed =>
      answers_of (visual_call env store applies instructions advisories complete closed) ?_,
    fun military kind addressed runway direction velocity calm counts complete =>
      answers_of (wind_call env store military kind addressed runway direction velocity calm
        counts complete) ?_,
    fun withholding extent provided closed violation =>
      answers_of (assist_call env store withholding extent provided closed violation) ?_⟩
  · refine ⟨(trigger_spec t f l a b c).1, fun ok => ⟨?_, (trigger_spec t f l a b c).2 ok⟩⟩
    rw [trigger_ok ok]
    exact appCode_ne _
  · refine ⟨(advisory_spec app fol ab caution position altitude direction known complete
      closed).1, fun ok => ⟨?_, (advisory_spec app fol ab caution position altitude direction
      known complete closed).2 ok⟩⟩
    simp only [advisory, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Four.words,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl | rfl) <;> exact comm_ne _ _ _ _
  · refine ⟨(separation_spec applies radar closed f l timed lo hi).1, fun ok => ⟨?_,
      (separation_spec applies radar closed f l timed lo hi).2 ok⟩⟩
    simp only [separation, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Three.words,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl)
    · exact radarW_ne _ _ _
    · exact intervalW_ne _ (ivW_ne _ _ _ _)
    · exact dutyW_ne _ _ _ _
  · refine ⟨(visual_spec applies instructions advisories complete closed).1, fun ok => ⟨?_,
      (visual_spec applies instructions advisories complete closed).2 ok⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ok
    simp only [visual, h1, h2, h3, h4, h5, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Two.words, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl) <;> exact comm_ne _ _ _ _
  · refine ⟨(wind_spec military kind addressed runway direction velocity calm counts
      complete).1, fun ok => ⟨?_, (wind_spec military kind addressed runway direction velocity
      calm counts complete).2 ok⟩⟩
    simp only [wind, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Three.words,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl) <;> exact comm_ne _ _ _ _
  · refine ⟨(assist_spec withholding extent provided closed violation).1, fun ok => ⟨?_,
      (assist_spec withholding extent provided closed violation).2 ok⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ok
    simp only [assist, h1, h2, h3, h4, h5, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact assistW_ne _ _ _ _

/-! ## The advisory on the trigger's reply -/

/-- The real call of `trigger` replies the code of the trigger's judgment `jt`, and the real call
of `advisory` on that reply answers the four items under the fact of `jt`. -/
def TriggerAdvisory (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (t f l a b c fol ab caution position altitude
    direction known complete closed : UInt64),
    triggerOk t f l a b c = true →
    (fol ≤ 3 ∧ ab ≤ 3 ∧ caution ≤ 3 ∧ position ≤ 3 ∧ altitude ≤ 3 ∧ direction ≤ 3 ∧
      known ≤ 3 ∧ complete ≤ 3 ∧ closed ≤ 3) →
    ∃ jt : Judgment, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt ∧
      Returned mod env store 14 [t, f, l, a, b, c] (One.words jt.code) ∧
      Answers mod env store 17
        [jt.code, fol, ab, caution, position, altitude, direction, known, complete, closed]
        Four.words fun out => ∀ j : Judgment,
          let m := advisoryOf fol ab caution position altitude direction known complete closed
          (out.1 = j.code ↔ m.Caution jt.fact j) ∧ (out.2.1 = j.code ↔ m.Position jt.fact j) ∧
            (out.2.2.1 = j.code ↔ m.Altitude jt.fact j) ∧
            (out.2.2.2 = j.code ↔ m.Direction jt.fact j)

theorem trigger_advisory : TriggerAdvisory compiled.module := by
  intro env store t f l a b c fol ab caution position altitude direction known complete closed
    tok aok
  obtain ⟨jt, ht, hjt⟩ := trigger_answers tok
  obtain ⟨jt', htr, hadv⟩ := advisory_after_trigger t f l a b c fol ab caution position altitude
    direction known complete closed tok aok
  have e : jt' = jt := by
    have := ((trigger_spec t f l a b c).2 tok jt').mpr htr
    rw [ht] at this
    exact (code_inj.mp this).symm
  subst e
  refine ⟨jt', htr, ?_, ?_⟩
  · rw [← ht]; exact trigger_call env store t f l a b c
  · have := advisory_call env store (trigger t f l a b c) fol ab caution position altitude
      direction known complete closed
    rw [ht] at this
    refine answers_of this fun j => ?_
    have h := hadv j
    rw [ht] at h
    exact h

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "trigger", 14), (0, "advisory", 17),
    (0, "separation", 23), (0, "visual", 24), (0, "wind", 27), (0, "assist", 29),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "trigger" = some 14 ∧ mod.findExport "advisory" = some 17 ∧
    mod.findExport "separation" = some 23 ∧ mod.findExport "visual" = some 24 ∧
    mod.findExport "wind" = some 27 ∧ mod.findExport "assist" = some 29 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 10 .i64, List.replicate 4 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 8 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[24]? =
      some ⟨List.replicate 5 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[27]? =
      some ⟨List.replicate 9 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[29]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store t f l a b c, Returned mod env store 14 [t, f, l, a, b, c]
      (One.words (trigger t f l a b c))) ∧
    (∀ env store app fol ab caution position altitude direction known complete closed,
      Returned mod env store 17
        [app, fol, ab, caution, position, altitude, direction, known, complete, closed]
        (Four.words (advisory app fol ab caution position altitude direction known complete
          closed))) ∧
    (∀ env store applies radar closed f l timed lo hi, Returned mod env store 23
      [applies, radar, closed, f, l, timed, lo, hi]
      (Three.words (separation applies radar closed f l timed lo hi))) ∧
    (∀ env store applies instructions advisories complete closed, Returned mod env store 24
      [applies, instructions, advisories, complete, closed]
      (Two.words (visual applies instructions advisories complete closed))) ∧
    (∀ env store military kind addressed runway direction velocity calm counts complete,
      Returned mod env store 27
        [military, kind, addressed, runway, direction, velocity, calm, counts, complete]
        (Three.words (wind military kind addressed runway direction velocity calm counts
          complete))) ∧
    (∀ env store withholding extent provided closed violation, Returned mod env store 29
      [withholding, extent, provided, closed, violation]
      (One.words (assist withholding extent provided closed violation)))

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, trigger_call, advisory_call, separation_call,
    visual_call, wind_call, assist_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms trigger_call
#print axioms advisory_call
#print axioms separation_call
#print axioms visual_call
#print axioms wind_call
#print axioms assist_call
#print axioms behavior
#print axioms trigger_advisory
#print axioms interface

end Demos.ATC.ArrivalDuty.Words
