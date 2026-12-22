module

public import Demos.ATC.TerminalVerified
public import Demos.ATC.TerminalCases
public import Verified.Call

@[expose] public section

/-! The exports of `atcTerminal.wasm`: `visual` (function 19), `tower` (20), `pilot` (21), `wake`
(22), `advisory` (23), `multiple` (24), `overtake` (25), `radar` (26), `exchange` (30), and
`joint` (40), with the words of `Demos/ATC/Terminal.lean`.  Every call keeps the store and returns
three words.

The theorems carry no premise on the host.  The host's obligations are the evidence that the
module documentation of `Demos/ATC/TerminalSpec.lean` lists.  Each call returns the
specification's results for the words of a typed row, and for any other words its malformed
result with a mask.  For the calls on evidence, bit `k` of the mask marks argument `k` out of
range (`mask_bit`); for `exchange` and `joint`, its bits mark a word that is no reachable state's,
no event's, or no row's findings word (`state_iff`, `event_iff`, `commonOk_iff`,
`methodOk_iff`).  The console
composes the calls: the findings words of `visual` and of a method's call are the arguments of
`joint` (`tower_pair`, `pilot_pair`), whose verdict word of 1 comes only from rows whose
conditions hold (`joint_met_words`) and is the radar call's visual code (`radar_tower`,
`radar_pilot`), and the state word that `exchange` returns is the state argument of its next call
over a chronological history, starting from 0 (`Histories`).  Each finding of a call is digit `k`
of its findings word (`results_digit`), and `Demos/ATC/TerminalMeaning.lean` states its meaning. -/

namespace Demos.ATC.Terminal

open Wasm LeanExe.Pipeline

def vals (ws : List UInt64) : List Value := ws.map Value.i64

/-- Every run of the function `idx` on the words `ws` returns the three words of `out` and keeps
the store. -/
def Returned (mod : Wasm.Module) (idx : Nat) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod idx store (vals ws).reverse fun final vs =>
    final = store ∧ vs = (vals [out.1, out.2.1, out.2.2]).reverse

/-! `visual`, function 19. -/

theorem visual_call (env : HostEnv Unit) (store : Store Unit)
    (fa fb before after perf wake closure routes weather pos sight lsuper air rotA crA rotB crB :
        UInt64) :
    Returned compiled.module 19 env store [fa, fb, before, after, perf, wake, closure, routes,
        weather, pos, sight, lsuper, air, rotA, crA, rotB, crB] (visual fa fb before after perf wake
        closure routes weather pos sight lsuper air rotA crA rotB crB) := by
  have h := compiled.visual.pure env store (fa, fb, before, after, perf, wake, closure, routes,
      weather, pos, sight, lsuper, air, rotA, crA, rotB, crB)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 17 words of `visual`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def VisualBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (fa fb before after perf wake closure routes weather pos sight lsuper air rotA crA rotB crB :
          UInt64),
    ∃ out, Returned mod 19 env store [fa, fb, before, after, perf, wake, closure, routes, weather,
          pos, sight, lsuper, air, rotA, crA, rotB, crB] out ∧
      (∀ r : Visual, r.words = [fa, fb, before, after, perf, wake, closure, routes, weather, pos,
          sight, lsuper, air, rotA, crA, rotB, crB] → out = results r.findings) ∧
      ((¬ ∃ r : Visual, r.words = [fa, fb, before, after, perf, wake, closure, routes, weather, pos,
          sight, lsuper, air, rotA, crA, rotB, crB]) →
        out = (7, 0, maskOf [(fa, top), (fb, top), (before, 2), (after, 2), (perf, 2), (wake, 2),
            (closure, 2), (routes, 2), (weather, 2), (pos, 2), (sight, 2), (lsuper, 2), (air, 4),
            (rotA, 2), (crA, 2), (rotB, 2), (crB, 2)]))

theorem visual_behavior : VisualBehavior compiled.module := by
  intro env store fa fb before after perf wake closure routes weather pos sight lsuper air rotA crA
      rotB crB
  refine ⟨_, visual_call env store fa fb before after perf wake closure routes weather pos sight
      lsuper air rotA crA rotB crB, fun r e => ?_, visual_malformed⟩
  simp only [Visual.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17
  exact visual_row r

/-! `tower`, function 20. -/

theorem tower_call (env : HostEnv Unit) (store : Store Unit)
    (comm sees adv app instr succ feas wakeReq adj auth : UInt64) :
    Returned compiled.module 20 env store [comm, sees, adv, app, instr, succ, feas, wakeReq, adj,
        auth] (tower comm sees adv app instr succ feas wakeReq adj auth) := by
  have h := compiled.tower.pure env store (comm, sees, adv, app, instr, succ, feas, wakeReq, adj,
      auth)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 10 words of `tower`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def TowerBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (comm sees adv app instr succ feas wakeReq adj auth : UInt64),
    ∃ out, Returned mod 20 env store [comm, sees, adv, app, instr, succ, feas, wakeReq, adj, auth]
          out ∧
      (∀ r : Tower, r.words = [comm, sees, adv, app, instr, succ, feas, wakeReq, adj, auth] → out =
          results r.findings) ∧
      ((¬ ∃ r : Tower, r.words = [comm, sees, adv, app, instr, succ, feas, wakeReq, adj, auth]) →
        out = (7, 0, maskOf [(comm, 2), (sees, 2), (adv, 2), (app, 2), (instr, 2), (succ, 2),
            (feas, 2), (wakeReq, 2), (adj, 2), (auth, 2)]))

theorem tower_behavior : TowerBehavior compiled.module := by
  intro env store comm sees adv app instr succ feas wakeReq adj auth
  refine ⟨_, tower_call env store comm sees adv app instr succ feas wakeReq adj auth, fun r e => ?_,
      tower_malformed⟩
  simp only [Tower.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  exact tower_row r

/-! `pilot`, function 21. -/

theorem pilot_call (env : HostEnv Unit) (store : Store Unit)
    (comm reach exch conv inf trans coord mexp proj instr merged obs : UInt64) :
    Returned compiled.module 21 env store [comm, reach, exch, conv, inf, trans, coord, mexp, proj,
        instr, merged, obs] (pilot comm reach exch conv inf trans coord mexp proj instr merged obs)
        := by
  have h := compiled.pilot.pure env store (comm, reach, exch, conv, inf, trans, coord, mexp, proj,
      instr, merged, obs)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 12 words of `pilot`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def PilotBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (comm reach exch conv inf trans coord mexp proj instr merged obs : UInt64),
    ∃ out, Returned mod 21 env store [comm, reach, exch, conv, inf, trans, coord, mexp, proj, instr,
          merged, obs] out ∧
      (∀ r : Pilot, r.words = [comm, reach, exch, conv, inf, trans, coord, mexp, proj, instr,
          merged, obs] → out = results r.findings) ∧
      ((¬ ∃ r : Pilot, r.words = [comm, reach, exch, conv, inf, trans, coord, mexp, proj, instr,
          merged, obs]) →
        out = (7, 0, maskOf [(comm, 2), (reach, 2), (exch, 3), (conv, 2), (inf, 2), (trans, 2),
            (coord, 2), (mexp, 2), (proj, top), (instr, 2), (merged, 2), (obs, top)]))

theorem pilot_behavior : PilotBehavior compiled.module := by
  intro env store comm reach exch conv inf trans coord mexp proj instr merged obs
  refine ⟨_, pilot_call env store comm reach exch conv inf trans coord mexp proj instr merged obs,
      fun r e => ?_, pilot_malformed⟩
  simp only [Pilot.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  exact pilot_row r

/-! `wake`, function 22. -/

theorem wake_call (env : HostEnv Unit) (store : Store Unit)
    (req prov : UInt64) :
    Returned compiled.module 22 env store [req, prov] (wake req prov) := by
  have h := compiled.wake.pure env store (req, prov)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 2 words of `wake`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def WakeBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (req prov : UInt64),
    ∃ out, Returned mod 22 env store [req, prov] out ∧
      (∀ r : Wake, r.words = [req, prov] → out = results r.findings) ∧
      ((¬ ∃ r : Wake, r.words = [req, prov]) →
        out = (7, 0, maskOf [(req, 2), (prov, 2)]))

theorem wake_behavior : WakeBehavior compiled.module := by
  intro env store req prov
  refine ⟨_, wake_call env store req prov, fun r e => ?_, wake_malformed⟩
  simp only [Wake.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2⟩ := e
  subst r1 r2
  exact wake_row r

/-! `advisory`, function 23. -/

theorem advisory_call (env : HostEnv Unit) (store : Store Unit)
    (classD sep onA onB manA manB opp omitA omitB issA issB judA judB freqA freqB classA : UInt64) :
    Returned compiled.module 23 env store [classD, sep, onA, onB, manA, manB, opp, omitA, omitB,
        issA, issB, judA, judB, freqA, freqB, classA] (advisory classD sep onA onB manA manB opp
        omitA omitB issA issB judA judB freqA freqB classA) := by
  have h := compiled.advisory.pure env store (classD, sep, onA, onB, manA, manB, opp, omitA, omitB,
      issA, issB, judA, judB, freqA, freqB, classA)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 16 words of `advisory`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def AdvisoryBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (classD sep onA onB manA manB opp omitA omitB issA issB judA judB freqA freqB classA :
          UInt64),
    ∃ out, Returned mod 23 env store [classD, sep, onA, onB, manA, manB, opp, omitA, omitB, issA,
          issB, judA, judB, freqA, freqB, classA] out ∧
      (∀ r : Advisory, r.words = [classD, sep, onA, onB, manA, manB, opp, omitA, omitB, issA, issB,
          judA, judB, freqA, freqB, classA] → out = results r.findings) ∧
      ((¬ ∃ r : Advisory, r.words = [classD, sep, onA, onB, manA, manB, opp, omitA, omitB, issA,
          issB, judA, judB, freqA, freqB, classA]) →
        out = (7, 0, maskOf [(classD, 2), (sep, top), (onA, 2), (onB, 2), (manA, 4), (manB, 4),
            (opp, 2), (omitA, 2), (omitB, 2), (issA, 2), (issB, 2), (judA, 2), (judB, 2),
            (freqA, 2), (freqB, 2), (classA, 2)]))

theorem advisory_behavior : AdvisoryBehavior compiled.module := by
  intro env store classD sep onA onB manA manB opp omitA omitB issA issB judA judB freqA freqB
      classA
  refine ⟨_, advisory_call env store classD sep onA onB manA manB opp omitA omitB issA issB judA
      judB freqA freqB classA, fun r e => ?_, advisory_malformed⟩
  simp only [Advisory.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
  exact advisory_row r

/-! `multiple`, function 24. -/

theorem multiple_call (env : HostEnv Unit) (store : Store Unit)
    (infA infB touched visApp estA estB inter sepVis par sep order sepEst sight instr : UInt64) :
    Returned compiled.module 24 env store [infA, infB, touched, visApp, estA, estB, inter, sepVis,
        par, sep, order, sepEst, sight, instr] (multiple infA infB touched visApp estA estB inter
        sepVis par sep order sepEst sight instr) := by
  have h := compiled.multiple.pure env store (infA, infB, touched, visApp, estA, estB, inter,
      sepVis, par, sep, order, sepEst, sight, instr)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 14 words of `multiple`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def MultipleBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (infA infB touched visApp estA estB inter sepVis par sep order sepEst sight instr : UInt64),
    ∃ out, Returned mod 24 env store [infA, infB, touched, visApp, estA, estB, inter, sepVis, par,
          sep, order, sepEst, sight, instr] out ∧
      (∀ r : Multiple, r.words = [infA, infB, touched, visApp, estA, estB, inter, sepVis, par, sep,
          order, sepEst, sight, instr] → out = results r.findings) ∧
      ((¬ ∃ r : Multiple, r.words = [infA, infB, touched, visApp, estA, estB, inter, sepVis, par,
          sep, order, sepEst, sight, instr]) →
        out = (7, 0, maskOf [(infA, 2), (infB, 2), (touched, 2), (visApp, 2), (estA, 2), (estB, 2),
            (inter, 2), (sepVis, 2), (par, 2), (sep, top), (order, 2), (sepEst, 2), (sight, 2),
            (instr, 2)]))

theorem multiple_behavior : MultipleBehavior compiled.module := by
  intro env store infA infB touched visApp estA estB inter sepVis par sep order sepEst sight instr
  refine ⟨_, multiple_call env store infA infB touched visApp estA estB inter sepVis par sep order
      sepEst sight instr, fun r e => ?_, multiple_malformed⟩
  simp only [Multiple.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  exact multiple_row r

/-! `overtake`, function 25. -/

theorem overtake_call (env : HostEnv Unit) (store : Store Unit)
    (par sep adj ovt tvis inside past wakeReq : UInt64) :
    Returned compiled.module 25 env store [par, sep, adj, ovt, tvis, inside, past, wakeReq]
        (overtake par sep adj ovt tvis inside past wakeReq) := by
  have h := compiled.overtake.pure env store (par, sep, adj, ovt, tvis, inside, past, wakeReq)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 8 words of `overtake`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def OvertakeBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (par sep adj ovt tvis inside past wakeReq : UInt64),
    ∃ out, Returned mod 25 env store [par, sep, adj, ovt, tvis, inside, past, wakeReq] out ∧
      (∀ r : Overtake, r.words = [par, sep, adj, ovt, tvis, inside, past, wakeReq] → out = results
          r.findings) ∧
      ((¬ ∃ r : Overtake, r.words = [par, sep, adj, ovt, tvis, inside, past, wakeReq]) →
        out = (7, 0, maskOf [(par, 2), (sep, top), (adj, 2), (ovt, 2), (tvis, 2), (inside, 2),
            (past, 2), (wakeReq, 2)]))

theorem overtake_behavior : OvertakeBehavior compiled.module := by
  intro env store par sep adj ovt tvis inside past wakeReq
  refine ⟨_, overtake_call env store par sep adj ovt tvis inside past wakeReq, fun r e => ?_,
      overtake_malformed⟩
  simp only [Overtake.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8
  exact overtake_row r

/-! `radar`, function 26. -/

theorem radar_call (env : HostEnv Unit) (store : Store Unit)
    (service method vis vertical isr resolved identified lateral courseA patternA courseB patternB
        vfrRotor otherRotor advDue advIss alertDue alertIss : UInt64) :
    Returned compiled.module 26 env store [service, method, vis, vertical, isr, resolved,
        identified, lateral, courseA, patternA, courseB, patternB, vfrRotor, otherRotor, advDue,
        advIss, alertDue, alertIss] (radar service method vis vertical isr resolved identified
        lateral courseA patternA courseB patternB vfrRotor otherRotor advDue advIss alertDue
        alertIss) := by
  have h := compiled.radar.pure env store (service, method, vis, vertical, isr, resolved,
      identified, lateral, courseA, patternA, courseB, patternB, vfrRotor, otherRotor, advDue,
      advIss, alertDue, alertIss)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 18 words of `radar`: the words of a typed row give the row's results, and any other
words give 7, 0, and the mask of the words above their ranges. -/
def RadarBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
      (service method vis vertical isr resolved identified lateral courseA patternA courseB patternB
          vfrRotor otherRotor advDue advIss alertDue alertIss : UInt64),
    ∃ out, Returned mod 26 env store [service, method, vis, vertical, isr, resolved, identified,
          lateral, courseA, patternA, courseB, patternB, vfrRotor, otherRotor, advDue, advIss,
          alertDue, alertIss] out ∧
      (∀ r : Radar, r.words = [service, method, vis, vertical, isr, resolved, identified, lateral,
          courseA, patternA, courseB, patternB, vfrRotor, otherRotor, advDue, advIss, alertDue,
          alertIss] → out = results r.findings) ∧
      ((¬ ∃ r : Radar, r.words = [service, method, vis, vertical, isr, resolved, identified,
          lateral, courseA, patternA, courseB, patternB, vfrRotor, otherRotor, advDue, advIss,
          alertDue, alertIss]) →
        out = (7, 0, maskOf [(service, 5), (method, 3), (vis, 4), (vertical, top), (isr, 2),
            (resolved, 2), (identified, 2), (lateral, top), (courseA, 2), (patternA, 2),
            (courseB, 2), (patternB, 2), (vfrRotor, 2), (otherRotor, 2), (advDue, 2), (advIss, 2),
            (alertDue, 2), (alertIss, 2)]))

theorem radar_behavior : RadarBehavior compiled.module := by
  intro env store service method vis vertical isr resolved identified lateral courseA patternA
      courseB patternB vfrRotor otherRotor advDue advIss alertDue alertIss
  refine ⟨_, radar_call env store service method vis vertical isr resolved identified lateral
      courseA patternA courseB patternB vfrRotor otherRotor advDue advIss alertDue alertIss, fun r e
      => ?_, radar_malformed⟩
  simp only [Radar.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18
  exact radar_row r

/-! `exchange`, function 30. -/

theorem exchange_call (env : HostEnv Unit) (store : Store Unit) (state event : UInt64) :
    Returned compiled.module 30 env store [state, event] (exchange state event) := by
  have h := compiled.exchange.pure env store (state, event)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every state word and event word of `exchange`: the code of a reachable state and of an event
give the next state and its paths, and any other words give 0, 7, and the mask, whose bit 0 marks
a state word that is no reachable state's and bit 1 an event word that is no event's
(`state_iff`, `event_iff`). -/
def ExchangeBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (state event : UInt64),
    ∃ out, Returned mod 30 env store [state, event] out ∧
      (∀ (x : Exchange) (e : Event), x.Canonical → x.code = state → e.code = event →
        out = x.results e) ∧
      ((¬ ∃ (x : Exchange) (e : Event), x.Canonical ∧ x.code = state ∧ e.code = event) →
        out = (0, 7, (if (state < 24 && state % 8 ≤ 4) = true then 0 else 1) +
          2 * (if eventOk event = true then 0 else 1)))

theorem exchange_behavior : ExchangeBehavior compiled.module := by
  intro env store state event
  refine ⟨_, exchange_call env store state event, fun x e hx hs he => ?_, exchange_malformed⟩
  subst hs he
  exact exchange_row x hx e

theorem step_canonical (x : Exchange) (hx : x.Canonical) (e : Event) : (x.step e).Canonical :=
  ⟨advance_le controllerPath x.controller e hx.1, advance_le pilotPath x.pilot e hx.2⟩

/-- A host passes the state word that one call of `exchange` returns to the next call for the same
pair. -/
def ExchangeCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    Exchange → List Event → Prop
  | _, [] => True
  | x, e :: es =>
    Returned mod 30 env store [x.code, e.code] (x.results e) ∧
      ExchangeCalls mod env store (x.step e) es

/-- Every chronological history of one pair through `exchange` from state 0: each call returns the
words of the reducer's next state and of its paths, so that the state after the last call is the
code of `Exchange.initial.run hs`, whose paths are `Paths.of hs` (`run_paths`). -/
def Histories (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (hs : List Event),
    ExchangeCalls mod env store Exchange.initial hs

theorem exchange_calls (env : HostEnv Unit) (store : Store Unit) (x : Exchange)
    (hx : x.Canonical) (hs : List Event) : ExchangeCalls compiled.module env store x hs := by
  induction hs generalizing x with
  | nil => trivial
  | cons e hs ih =>
    refine ⟨?_, ih _ (step_canonical x hx e)⟩
    have c := exchange_call env store x.code e.code
    rw [show exchange x.code e.code = x.call e from rfl, exchange_row x hx e] at c
    exact c

theorem histories : Histories compiled.module := fun env store hs =>
  exchange_calls env store _ ⟨Nat.zero_le _, Nat.zero_le _⟩ hs

theorem initial_code : Exchange.initial.code = 0 := rfl

/-! `joint`, function 40. -/

theorem joint_call (env : HostEnv Unit) (store : Store Unit) (common method kind : UInt64) :
    Returned compiled.module 40 env store [common, method, kind] (joint common method kind) := by
  have h := compiled.joint.pure env store (common, method, kind)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every three words of `joint`: the words of a canonical joint condition give its verdict and
the verdicts of its two parts, and any other words give 7, 0, and the mask, whose bit 0 marks a
common word that is the findings word of no `Visual` row, bit 1 a method word that is the findings
word of no row of the method, or any method word when the method code is neither 1 nor 2, and
bit 2 a method code other than 1 and 2 (`commonOk_iff`, `methodOk_iff`, `kind_iff`). -/
def JointBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (common method kind : UInt64),
    ∃ out, Returned mod 40 env store [common, method, kind] out ∧
      (∀ j : Joint, j.Canonical → j.words = [common, method, kind] → out = j.results) ∧
      ((¬ ∃ j : Joint, j.Canonical ∧ j.words = [common, method, kind]) →
        out = (7, 0, (if commonOk common = true then 0 else 1) +
          2 * ((if methodOk method kind = true then 0 else 1) +
            2 * (if (kind == 1 || kind == 2) = true then 0 else 1))))

theorem joint_behavior : JointBehavior compiled.module := by
  intro env store common method kind
  refine ⟨_, joint_call env store common method kind, fun j hj e => ?_, joint_malformed⟩
  simp only [Joint.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3⟩ := e
  subst r1 r2 r3
  exact joint_row j hj

/-! Readings of the results. -/

theorem code_eq (f g : Finding) : f.code = g.code ↔ f = g := by
  cases f <;> cases g <;> decide

/-- Finding `k` of a call's findings word, read on the natural number of the word. -/
theorem finding_word (fs : List Finding) (hl : fs.length ≤ 21) (k : Nat) (hk : k < fs.length)
    (f : Finding) : (findingsWord fs).toNat / 8 ^ k % 8 = f.code.toNat ↔ fs[k]? = some f := by
  rw [findingsWord_toNat fs hl, packB_div 8 _ (codes_lt fs) k (by simpa using hk),
    List.getElem_map, List.getElem?_eq_getElem hk, Option.some.injEq, UInt64.toNat_inj, code_eq]

theorem verdict_one (fs : List Finding) : (results fs).1 = 1 ↔ verdictOf fs = .met := by
  show (verdictOf fs).code = 1 ↔ _
  generalize verdictOf fs = f
  cases f <;> decide

theorem verdict_two (fs : List Finding) : (results fs).1 = 2 ↔ verdictOf fs = .failed := by
  show (verdictOf fs).code = 2 ↔ _
  generalize verdictOf fs = f
  cases f <;> decide

theorem verdict_three (fs : List Finding) :
    (results fs).1 = 3 ↔ verdictOf fs = .incomplete := by
  show (verdictOf fs).code = 3 ↔ _
  generalize verdictOf fs = f
  cases f <;> decide

theorem joint_first (j : Joint) : j.results.1 = j.verdict.code := rfl

theorem joint_code (j : Joint) (f : Finding) : j.results.1 = f.code ↔ j.verdict = f := by
  show j.verdict.code = f.code ↔ _
  exact code_eq _ _

/-- The `visual` call on the words of a pair: verdict 1 exactly when the common conditions of
§7-2-1a and N JO 7110.801 hold, 2 exactly when one is violated, and 3 otherwise. -/
theorem visual_meaning (env : HostEnv Unit) (store : Store Unit) (v : Visual) :
    Returned compiled.module 19 env store v.words (results v.findings) ∧
    ((results v.findings).1 = 1 ↔ v.Holds) ∧ ((results v.findings).1 = 2 ↔ v.Fails) ∧
    ((results v.findings).1 = 3 ↔ ¬ v.Holds ∧ ¬ v.Fails) := by
  refine ⟨?_, by rw [verdict_one, visual_met], by rw [verdict_two, visual_failed],
    by rw [verdict_three, visual_incomplete]⟩
  have c := visual_call env store v.flightA v.flightB v.before.code v.after.code
    v.performance.code v.wake.code v.closure.code v.routes.code v.weather.code v.position.code
    v.sight.code v.leaderSuper.code v.airspace.code v.rotorA.code v.crossingA.code v.rotorB.code
    v.crossingB.code
  rw [show visual v.flightA v.flightB v.before.code v.after.code v.performance.code v.wake.code
      v.closure.code v.routes.code v.weather.code v.position.code v.sight.code
      v.leaderSuper.code v.airspace.code v.rotorA.code v.crossingA.code v.rotorB.code
      v.crossingB.code = v.call from rfl, visual_row] at c
  exact c

theorem tower_returns (env : HostEnv Unit) (store : Store Unit) (t : Tower) :
    Returned compiled.module 20 env store t.words (results t.findings) := by
  have c := tower_call env store t.communication.code t.seesBoth.code t.advisories.code
      t.applies.code t.instructions.code t.successive.code t.feasible.code t.wakeRequired.code
      t.adjacent.code t.authorized.code
  rw [show tower t.communication.code t.seesBoth.code t.advisories.code t.applies.code
      t.instructions.code t.successive.code t.feasible.code t.wakeRequired.code t.adjacent.code
      t.authorized.code = t.call from rfl, tower_row] at c
  exact c

theorem pilot_returns (env : HostEnv Unit) (store : Store Unit) (p : Pilot) :
    Returned compiled.module 21 env store p.words (results p.findings) := by
  have c := pilot_call env store p.communication.code p.reachable.code p.exchange.code
      p.converging.code p.informed.code p.transfer.code p.coordinated.code p.mergeExpected.code
      p.projected p.instructions.code p.merged.code p.observed
  rw [show pilot p.communication.code p.reachable.code p.exchange.code p.converging.code
      p.informed.code p.transfer.code p.coordinated.code p.mergeExpected.code p.projected
      p.instructions.code p.merged.code p.observed = p.call from rfl, pilot_row] at c
  exact c

theorem wake_returns (env : HostEnv Unit) (store : Store Unit) (w : Wake) :
    Returned compiled.module 22 env store w.words (results w.findings) := by
  have c := wake_call env store w.required.code w.provided.code
  rw [show wake w.required.code w.provided.code = w.call from rfl, wake_row] at c
  exact c

theorem advisory_returns (env : HostEnv Unit) (store : Store Unit) (r : Advisory) :
    Returned compiled.module 23 env store r.words (results r.findings) := by
  have c := advisory_call env store r.classD.code r.separation r.onA.code r.onB.code
      r.maneuverA.code r.maneuverB.code r.opposing.code r.omitA.code r.omitB.code r.issuedA.code
      r.issuedB.code r.judgmentA.code r.judgmentB.code r.frequencyA.code r.frequencyB.code
      r.classA.code
  rw [show advisory r.classD.code r.separation r.onA.code r.onB.code r.maneuverA.code
      r.maneuverB.code r.opposing.code r.omitA.code r.omitB.code r.issuedA.code r.issuedB.code
      r.judgmentA.code r.judgmentB.code r.frequencyA.code r.frequencyB.code r.classA.code = r.call
      from rfl, advisory_row] at c
  exact c

theorem multiple_returns (env : HostEnv Unit) (store : Store Unit) (m : Multiple) :
    Returned compiled.module 24 env store m.words (results m.findings) := by
  have c := multiple_call env store m.informedA.code m.informedB.code m.touched.code
      m.visualApplied.code m.establishedA.code m.establishedB.code m.intersect.code
      m.separatedUntilVisual.code m.parallel.code m.separation m.orderIdentified.code
      m.separatedUntilEstablished.code m.sightReported.code m.instructed.code
  rw [show multiple m.informedA.code m.informedB.code m.touched.code m.visualApplied.code
      m.establishedA.code m.establishedB.code m.intersect.code m.separatedUntilVisual.code
      m.parallel.code m.separation m.orderIdentified.code m.separatedUntilEstablished.code
      m.sightReported.code m.instructed.code = m.call from rfl, multiple_row] at c
  exact c

theorem overtake_returns (env : HostEnv Unit) (store : Store Unit) (o : Overtake) :
    Returned compiled.module 25 env store o.words (results o.findings) := by
  have c := overtake_call env store o.parallel.code o.separation o.adjacent.code o.overtaking.code
      o.towerVisual.code o.inside.code o.past.code o.wakeRequired.code
  rw [show overtake o.parallel.code o.separation o.adjacent.code o.overtaking.code
      o.towerVisual.code o.inside.code o.past.code o.wakeRequired.code = o.call from rfl,
      overtake_row] at c
  exact c

theorem radar_returns (env : HostEnv Unit) (store : Store Unit) (r : Radar) :
    Returned compiled.module 26 env store r.words (results r.findings) := by
  have c := radar_call env store r.service.code r.method.code r.visual.code r.vertical r.isr.code
      r.resolved.code r.identified.code r.lateral r.courseA.code r.patternA.code r.courseB.code
      r.patternB.code r.vfrRotor.code r.otherRotor.code r.advisoryDue.code r.advisoryIssued.code
      r.alertDue.code r.alertIssued.code
  rw [show radar r.service.code r.method.code r.visual.code r.vertical r.isr.code r.resolved.code
      r.identified.code r.lateral r.courseA.code r.patternA.code r.courseB.code r.patternB.code
      r.vfrRotor.code r.otherRotor.code r.advisoryDue.code r.advisoryIssued.code r.alertDue.code
      r.alertIssued.code = r.call from rfl, radar_row] at c
  exact c

theorem joint_meaning (env : HostEnv Unit) (store : Store Unit) (j : Joint) (hj : j.Canonical) :
    Returned compiled.module 40 env store j.words j.results := by
  have c := joint_call env store (findingsWord j.common) (findingsWord j.findings) j.method.code
  rw [show joint (findingsWord j.common) (findingsWord j.findings) j.method.code = j.call
      from rfl, joint_row j hj] at c
  exact c

/-- The calls of a pair under the tower method: `visual` and `tower` on their rows' words, and
`joint` on their findings words with method 1, whose verdict is 1 exactly when the conditions of
both hold, 2 exactly when a condition of either is violated, and 3 otherwise. -/
theorem tower_pair (env : HostEnv Unit) (store : Store Unit) (v : Visual) (t : Tower) :
    Returned compiled.module 19 env store v.words (results v.findings) ∧
    Returned compiled.module 20 env store t.words (results t.findings) ∧
    Returned compiled.module 40 env store
      [(results v.findings).2.1, (results t.findings).2.1, 1] (Joint.ofTower v t).results ∧
    ((Joint.ofTower v t).results.1 = 1 ↔ v.Holds ∧ t.Holds) ∧
    ((Joint.ofTower v t).results.1 = 2 ↔ v.Fails ∨ t.Fails) ∧
    ((Joint.ofTower v t).results.1 = 3 ↔ ¬ (v.Holds ∧ t.Holds) ∧ ¬ (v.Fails ∨ t.Fails)) := by
  obtain ⟨m, f, i⟩ := joint_tower v t
  exact ⟨(visual_meaning env store v).1, tower_returns env store t,
    joint_meaning env store (Joint.ofTower v t) ⟨⟨v, rfl⟩, .inl ⟨rfl, t, rfl⟩⟩,
    (joint_code _ .met).trans m,
    (joint_code _ .failed).trans f, (joint_code _ .incomplete).trans i⟩

/-- The calls of a pair under the pilot method: `exchange` over the pair's chronological history
from state 0, whose paths are those of the pilot row, `visual` and `pilot` on their rows' words,
and `joint` on their findings words with method 2. -/
theorem pilot_pair (env : HostEnv Unit) (store : Store Unit) (v : Visual) (p : Pilot)
    (hs : List Event) (hp : p.exchange = Paths.of hs) :
    ExchangeCalls compiled.module env store Exchange.initial hs ∧
    (Exchange.initial.run hs).paths = p.exchange ∧
    Returned compiled.module 19 env store v.words (results v.findings) ∧
    Returned compiled.module 21 env store p.words (results p.findings) ∧
    Returned compiled.module 40 env store
      [(results v.findings).2.1, (results p.findings).2.1, 2] (Joint.ofPilot v p).results ∧
    ((Joint.ofPilot v p).results.1 = 1 ↔ v.Holds ∧ p.Holds) ∧
    ((Joint.ofPilot v p).results.1 = 2 ↔ v.Fails ∨ p.Fails) ∧
    ((Joint.ofPilot v p).results.1 = 3 ↔ ¬ (v.Holds ∧ p.Holds) ∧ ¬ (v.Fails ∨ p.Fails)) := by
  obtain ⟨m, f, i⟩ := joint_pilot v p
  exact ⟨histories env store hs, by rw [run_paths, hp], (visual_meaning env store v).1,
    pilot_returns env store p,
    joint_meaning env store (Joint.ofPilot v p) ⟨⟨v, rfl⟩, .inr ⟨rfl, p, rfl⟩⟩,
    (joint_code _ .met).trans m, (joint_code _ .failed).trans f,
    (joint_code _ .incomplete).trans i⟩

/-- Finding `k` of a call's findings word, which the call returns as its second word: digit `k`
in base 8 is the code of `f` exactly when finding `k` of the row is `f`.  With the theorems
`X_returns` and the readings of `Demos/ATC/TerminalMeaning.lean`, it states each finding of a call
on a row's words in the request's terms. -/
theorem results_digit (fs : List Finding) (hl : fs.length ≤ 21) (k : Nat) (hk : k < fs.length)
    (f : Finding) : (results fs).2.1.toNat / 8 ^ k % 8 = f.code.toNat ↔ fs[k]? = some f :=
  finding_word fs hl k hk f

/-- A joint verdict word of 1 comes only from the findings words of a `Visual` row and of a row
of the method, the conditions of both of which hold. -/
theorem joint_met_words (env : HostEnv Unit) (store : Store Unit) (common method kind : UInt64) :
    ∃ out, Returned compiled.module 40 env store [common, method, kind] out ∧
      (out.1 = 1 → ∃ v : Visual, findingsWord v.findings = common ∧ v.Holds ∧
        ((kind = 1 ∧ ∃ t : Tower, findingsWord t.findings = method ∧ t.Holds) ∨
          (kind = 2 ∧ ∃ p : Pilot, findingsWord p.findings = method ∧ p.Holds))) := by
  obtain ⟨out, c, hrow, hbad⟩ := joint_behavior env store common method kind
  refine ⟨out, c, fun h1 => ?_⟩
  by_cases hj : ∃ j : Joint, j.Canonical ∧ j.words = [common, method, kind]
  · obtain ⟨j, hc, hw⟩ := hj
    have ho := hrow j hc hw
    subst ho
    have hm : j.verdict = .met := (joint_code j .met).mp h1
    rcases j with ⟨cs, m, fs⟩
    obtain ⟨⟨v, rfl⟩, h⟩ := hc
    simp only [Joint.words, List.cons.injEq, and_true] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    rcases h with ⟨rfl, t, rfl⟩ | ⟨rfl, p, rfl⟩
    · have := ((joint_tower v t).1).mp hm
      exact ⟨v, rfl, this.1, .inl ⟨rfl, t, rfl, this.2⟩⟩
    · have := ((joint_pilot v p).1).mp hm
      exact ⟨v, rfl, this.1, .inr ⟨rfl, p, rfl, this.2⟩⟩
  · rw [hbad hj] at h1
    exact absurd (show (7 : UInt64) = 1 from h1) (by decide)

/-- The calls of a pair under the tower method followed by the radar call, whose visual code is
the verdict word that `joint` returns: the radar call's visual method is met exactly when it
applies under §7-6-2 and the conditions of both calls hold, and failed exactly when it applies
and one of them is violated. -/
theorem radar_tower (env : HostEnv Unit) (store : Store Unit) (v : Visual) (t : Tower)
    (r : Radar) (hr : r.visual = (Joint.ofTower v t).verdict) :
    Returned compiled.module 19 env store v.words (results v.findings) ∧
    Returned compiled.module 20 env store t.words (results t.findings) ∧
    Returned compiled.module 40 env store
      [(results v.findings).2.1, (results t.findings).2.1, 1] (Joint.ofTower v t).results ∧
    (Joint.ofTower v t).results.1 = r.visual.code ∧
    Returned compiled.module 26 env store r.words (results r.findings) ∧
    (r.findings[0]? = some .met ↔ r.Uses .visual ∧ r.service = .basic ∧ v.Holds ∧ t.Holds) ∧
    (r.findings[0]? = some .failed ↔
      r.Uses .visual ∧ r.service = .basic ∧ (v.Fails ∨ t.Fails)) := by
  obtain ⟨c1, c2, c3, -⟩ := tower_pair env store v t
  exact ⟨c1, c2, c3, by rw [hr, joint_first], radar_returns env store r, radar_joint_tower r v t hr⟩

theorem radar_pilot (env : HostEnv Unit) (store : Store Unit) (v : Visual) (p : Pilot)
    (r : Radar) (hr : r.visual = (Joint.ofPilot v p).verdict) :
    Returned compiled.module 19 env store v.words (results v.findings) ∧
    Returned compiled.module 21 env store p.words (results p.findings) ∧
    Returned compiled.module 40 env store
      [(results v.findings).2.1, (results p.findings).2.1, 2] (Joint.ofPilot v p).results ∧
    (Joint.ofPilot v p).results.1 = r.visual.code ∧
    Returned compiled.module 26 env store r.words (results r.findings) ∧
    (r.findings[0]? = some .met ↔ r.Uses .visual ∧ r.service = .basic ∧ v.Holds ∧ p.Holds) ∧
    (r.findings[0]? = some .failed ↔
      r.Uses .visual ∧ r.service = .basic ∧ (v.Fails ∨ p.Fails)) := by
  exact ⟨(visual_meaning env store v).1, pilot_returns env store p,
    joint_meaning env store (Joint.ofPilot v p) ⟨⟨v, rfl⟩, .inr ⟨rfl, p, rfl⟩⟩,
    by rw [hr, joint_first], radar_returns env store r, radar_joint_pilot r v p hr⟩


/-! The module. -/

/-- The behavior of every export. -/
def Behavior (mod : Wasm.Module) : Prop :=
  VisualBehavior mod ∧ TowerBehavior mod ∧ PilotBehavior mod ∧ WakeBehavior mod ∧
    AdvisoryBehavior mod ∧ MultipleBehavior mod ∧ OvertakeBehavior mod ∧ RadarBehavior mod ∧
    ExchangeBehavior mod ∧ JointBehavior mod

theorem behavior : Behavior compiled.module :=
  ⟨visual_behavior, tower_behavior, pilot_behavior, wake_behavior, advisory_behavior,
    multiple_behavior, overtake_behavior, radar_behavior, exchange_behavior, joint_behavior⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "visual", 19), (0, "tower", 20), (0, "pilot", 21),
    (0, "wake", 22), (0, "advisory", 23), (0, "multiple", 24), (0, "overtake", 25),
    (0, "radar", 26), (0, "exchange", 30), (0, "joint", 40), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "visual" = some 19 ∧ mod.findExport "tower" = some 20 ∧
    mod.findExport "pilot" = some 21 ∧ mod.findExport "wake" = some 22 ∧
    mod.findExport "advisory" = some 23 ∧ mod.findExport "multiple" = some 24 ∧
    mod.findExport "overtake" = some 25 ∧ mod.findExport "radar" = some 26 ∧
    mod.findExport "exchange" = some 30 ∧ mod.findExport "joint" = some 40 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 17 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 10 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 12 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 2 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 16 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[24]? =
      some ⟨List.replicate 14 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 8 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 18 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[30]? =
      some ⟨List.replicate 2 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[40]? =
      some ⟨List.replicate 3 .i64, List.replicate 3 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-- Nonvacuous runs through the module, each on the words of a typed row of
`Demos/ATC/TerminalCases.lean`: the pair at FL179 and at FL180 under the tower method, the
controller-initiated exchange from state 0, the advisory omitted to aircraft B alone, and
malformed words of `visual`, with airspace code 5. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module 19 env store [179, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2]
      (1, 9817068105, 0) ∧
    Returned compiled.module 19 env store [180, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2]
      (2, 9817068106, 0) ∧
    Returned compiled.module 20 env store [1, 1, 1, 1, 1, 2, 0, 2, 2, 0] (1, 266825, 0) ∧
    Returned compiled.module 40 env store [9817068105, 266825, 1] (1, 9, 0) ∧
    Returned compiled.module 40 env store [9817068106, 266825, 1] (2, 10, 0) ∧
    ExchangeCalls compiled.module env store Exchange.initial Cases.controllerHistory ∧
    (Exchange.initial.run Cases.controllerHistory).code = 4 ∧
    (Exchange.initial.run Cases.controllerHistory).paths.code = 1 ∧
    Returned compiled.module 23 env store [1, 1000, 1, 1, 3, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2]
      (2, 17, 0) ∧
    (¬ ∃ r : Visual, r.words = [179, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5, 1, 2, 2, 2]) ∧
    Returned compiled.module 19 env store [179, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5, 1, 2, 2, 2]
      (7, 0, 4096) := by
  have v1 := visual_call env store 179 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2
  have v2 := visual_call env store 180 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2
  have t1 := tower_call env store 1 1 1 1 1 2 0 2 2 0
  have j1 := joint_call env store 9817068105 266825 1
  have j2 := joint_call env store 9817068106 266825 1
  have a1 := advisory_call env store 1 1000 1 1 3 3 1 2 2 1 2 2 2 1 1 2
  have v3 := visual_call env store 179 175 1 1 1 1 1 1 1 1 1 2 5 1 2 2 2
  have nm : ¬ ∃ r : Visual, r.words = [179, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5, 1, 2, 2, 2] := by
    rintro ⟨r, hw⟩
    simp only [Visual.words, List.cons.injEq] at hw
    have := bad_airspace r.airspace
    rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
    exact absurd this (by decide)
  have e1 : visual 179 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2 = (1, 9817068105, 0) := by decide +kernel
  have e2 : visual 180 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2 = (2, 9817068106, 0) := by decide +kernel
  have e3 : tower 1 1 1 1 1 2 0 2 2 0 = (1, 266825, 0) := by decide +kernel
  have e4 : joint 9817068105 266825 1 = (1, 9, 0) := by decide +kernel
  have e5 : joint 9817068106 266825 1 = (2, 10, 0) := by decide +kernel
  have e6 : advisory 1 1000 1 1 3 3 1 2 2 1 2 2 2 1 1 2 = (2, 17, 0) := by decide +kernel
  have e7 : visual 179 175 1 1 1 1 1 1 1 1 1 2 5 1 2 2 2 = (7, 0, 4096) := by decide +kernel
  rw [e1] at v1
  rw [e2] at v2
  rw [e3] at t1
  rw [e4] at j1
  rw [e5] at j2
  rw [e6] at a1
  rw [e7] at v3
  exact ⟨v1, v2, t1, j1, j2, histories env store _, by decide +kernel, by decide +kernel, a1, nm,
    v3⟩

#print axioms visual_behavior
#print axioms tower_behavior
#print axioms pilot_behavior
#print axioms wake_behavior
#print axioms advisory_behavior
#print axioms multiple_behavior
#print axioms overtake_behavior
#print axioms radar_behavior
#print axioms exchange_behavior
#print axioms joint_behavior
#print axioms histories
#print axioms visual_meaning
#print axioms tower_pair
#print axioms pilot_pair
#print axioms joint_met_words
#print axioms radar_tower
#print axioms radar_pilot
#print axioms interface
#print axioms nonvacuous_runs

end Demos.ATC.Terminal
