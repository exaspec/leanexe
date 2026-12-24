module

public import Demos.ATC.InspectionProof

@[expose] public section

/-! Cases of the criteria, each checked in the kernel.  The scenarios list events oldest first;
`check` grades a finding after them, and `check_spec` states that this grade is the
specification's `Graded`.  The scenarios cover an unusual condition after a daily inspection, an
accident or incident with a duty of its own beside the manual's schedule, an instruction that
omits a topic, a missing notification after snow removal, and the dissemination of a condition
through its report key, each with positive and negative variants.  `isolated` changes one
judgment or fact of each scope and shows that the grade changes with it. -/

namespace Demos.ATC.Inspection.Cases

open Demos.ATC.Inspection

/-- A history, newest first, from events listed oldest first. -/
def after (events : List Event) : List Event := events.reverse

/-- The grade of `f` for `k` after `events`, with `r` the report key of a dissemination or a
notification. -/
def check (a : Airport) (f : Finding) (events : List Event) (k r : Key) : Grade :=
  grade a f (run k (after events)) (run r (after events))

theorem check_spec (a : Airport) (f : Finding) (events : List Event) (k r : Key) :
    check a f events k r = Graded a f (after events) k r :=
  grade_run a f _ k r

/-- Whether `f` fits `k` with the report key `r` after `events`. -/
def fitsAfter (f : Finding) (events : List Event) (k r : Key) : Bool :=
  fits f (run k (after events)) (run r (after events))

/-- A certificated airport with the daily schedule and a snow and ice control plan. -/
def field : Airport := ⟨.yes, .no, .yes⟩

/-- The same airport under a manual that replaces the daily schedule. -/
def manualField : Airport := ⟨.yes, .yes, .yes⟩

def day : Key := ⟨.daily, 1, 0⟩
def day2 : Key := ⟨.daily, 11, 0⟩
def storm : Key := ⟨.unusual, 2, 0⟩
def incident : Key := ⟨.accident, 3, 0⟩
def period : Key := ⟨.manual, 4, 0⟩
def period2 : Key := ⟨.manual, 14, 0⟩
def member : Key := ⟨.person, 5, 0⟩
def lesson : Key := ⟨.instruction, 5, 0⟩
def ice : Key := ⟨.contaminant, 6, 0⟩
def iceTo (carrier : UInt64) : Key := ⟨.notice, 6, carrier⟩
def lights : Key := ⟨.lighting, 9, 0⟩
def lightsTo (carrier : UInt64) : Key := ⟨.notice, 9, carrier⟩
def event : Key := ⟨.snow, 7, 0⟩
def slush : Key := ⟨.contaminant, 8, 0⟩
def short (carrier : UInt64) : Key := ⟨.clearing, 8, carrier⟩
def equipment : Key := ⟨.equipment, 0, 0⟩
def notifying : Key := ⟨.planNotification, 0, 0⟩

/-- Judgments true on the points `ps` of `k`. -/
def yes (k : Key) (ps : List Point) : List Event := ps.map fun p => .judge k p true

/-! ## An unusual condition after a daily inspection -/

/-- The day's inspection is done and recorded; then a storm arises that may affect safe air
carrier operations. -/
def morning : List Event :=
  [.raise day, .discharge day] ++ yes day [.content, .retention] ++
    [.raise storm, .judge storm .requires true]

/-- The day's inspection is met and recorded, and the storm's inspection is pending: the
inspection before the storm does not cover it, even when the host reported it for the storm
before the storm arose.  When the time for the storm's inspection runs out, its inspection
fails, and a later inspection leaves it failed. -/
theorem unusual_after_daily :
    check field .inspection morning day day = .met ∧
    check field .inspectionRecord morning day day = .met ∧
    check field .inspection morning storm storm = .pending ∧
    check field .inspection ([.raise day, .discharge day, .discharge storm, .raise storm,
      .judge storm .requires true]) storm storm = .pending ∧
    check field .inspection (morning ++ [.lapse storm]) storm storm = .failed ∧
    check field .inspection (morning ++ [.lapse storm, .discharge storm]) storm storm =
      .failed := by
  decide +kernel

/-- An inspection after the storm meets its duty; one action meets the storm's duty and a new
day's duty when the host reports it for both keys; a storm judged not to affect safe operations
needs no inspection; a storm without that judgment is unknown when its time runs out; and the
storm's record applies once its inspection is done, also when it is done late. -/
theorem unusual_positive :
    check field .inspection (morning ++ [.discharge storm]) storm storm = .met ∧
    check field .inspection (morning ++ [.raise day2, .discharge day2, .discharge storm]) day2
      day2 = .met ∧
    check field .inspection (morning ++ [.raise day2, .discharge day2, .discharge storm]) storm
      storm = .met ∧
    check field .inspection ([.raise storm, .judge storm .requires false, .lapse storm]) storm
      storm = .met ∧
    check field .inspection ([.raise storm, .lapse storm]) storm storm = .unknown ∧
    check field .inspectionRecord morning storm storm = .met ∧
    check field .inspectionRecord (morning ++ [.discharge storm, .judge storm .content true])
      storm storm = .unknown ∧
    check field .inspectionRecord (morning ++ [.discharge storm, .judge storm .content true,
      .judge storm .retention false]) storm storm = .failed ∧
    check field .inspectionRecord (morning ++ [.lapse storm, .discharge storm,
      .judge storm .content false]) storm storm = .failed ∧
    check field .inspectionRecord (morning ++ [.judge storm .content true,
      .judge storm .retention true, .discharge storm]) storm storm = .unknown := by
  decide +kernel

/-! ## An accident or incident with a duty of its own -/

/-- Under the manual's schedule the manual's period is inspected; then an incident occurs. -/
def incidentDay : List Event :=
  [.raise period, .discharge period, .raise incident, .judge incident .requires true]

/-- The incident's inspection is pending after the period's inspection and fails when its time
runs out, whatever the manual's schedule; the period's inspection after the incident does not
cover it.  The daily schedule does not apply under the manual, the manual's period does, and an
unknown manual leaves a lapsed day unknown while the incident still fails. -/
theorem incident_independent :
    check manualField .inspection incidentDay period period = .met ∧
    check manualField .inspection incidentDay incident incident = .pending ∧
    check manualField .inspection (incidentDay ++ [.lapse incident]) incident incident =
      .failed ∧
    check field .inspection (incidentDay ++ [.lapse incident]) incident incident = .failed ∧
    check manualField .inspection (incidentDay ++ [.raise period2, .discharge period2,
      .lapse incident]) incident incident = .failed ∧
    check manualField .inspection ([.raise day, .lapse day]) day day = .met ∧
    check field .inspection ([.raise day, .lapse day]) day day = .failed ∧
    check manualField .inspection ([.raise period, .lapse period]) period period = .failed ∧
    check ⟨.yes, .unknown, .yes⟩ .inspection ([.raise day, .lapse day] ++ incidentDay ++
      [.lapse incident]) day day = .unknown ∧
    check ⟨.yes, .unknown, .yes⟩ .inspection ([.raise day, .lapse day] ++ incidentDay ++
      [.lapse incident]) incident incident = .failed := by
  decide +kernel

/-- One inspection after the incident meets both its duty and a new period's when the host
reports it for both keys; an airport without a certificate has no duty; an event judged not to
be an accident or incident needs no inspection; a second raise of the same period makes its
grades inconsistent. -/
theorem incident_positive :
    check manualField .inspection (incidentDay ++ [.raise period2, .discharge period2,
      .discharge incident]) incident incident = .met ∧
    check ⟨.no, .yes, .yes⟩ .inspection (incidentDay ++ [.lapse incident]) incident incident =
      .met ∧
    check field .inspection ([.raise incident, .judge incident .requires false,
      .lapse incident]) incident incident = .met ∧
    check manualField .inspection (incidentDay ++ [.raise period2, .discharge period2,
      .discharge incident]) period2 period2 = .met ∧
    check manualField .inspection (incidentDay ++ [.raise period, .discharge period]) period
      period = .inconsistent := by
  decide +kernel

/-! ## An instruction that omits a topic -/

/-- A member's instruction is completed; it covers four topics and omits discrepancy
reporting. -/
def training : List Event :=
  [.raise lesson, .discharge lesson] ++
    yes lesson [.familiarity, .emergency, .notam, .pedestrians, .dated, .content, .retention] ++
    [.judge lesson .discrepancy false]

/-- The instruction and four topics are met, the omitted topic fails, and the training record is
met.  A topic that was not judged is unknown; topic judgments before the instruction count for
nothing; an instruction whose time ran out fails, a completion after the lapse leaves it failed,
and the late instruction's omitted topic still fails. -/
theorem omitted_topic :
    check field .instruction training lesson lesson = .met ∧
    check field .familiarity training lesson lesson = .met ∧
    check field .emergency training lesson lesson = .met ∧
    check field .notam training lesson lesson = .met ∧
    check field .pedestrians training lesson lesson = .met ∧
    check field .discrepancy training lesson lesson = .failed ∧
    check field .trainingRecord training lesson lesson = .met ∧
    check field .discrepancy (training.take 9) lesson lesson = .unknown ∧
    check field .discrepancy ([.raise lesson, .judge lesson .discrepancy true,
      .discharge lesson]) lesson lesson = .unknown ∧
    check field .instruction ([.raise lesson, .lapse lesson, .discharge lesson]) lesson lesson =
      .failed ∧
    check field .discrepancy ([.raise lesson, .lapse lesson, .discharge lesson,
      .judge lesson .discrepancy false]) lesson lesson = .failed ∧
    check field .qualification ([.judge member .qualified true]) member member = .met ∧
    check field .qualification [] member member = .unknown := by
  decide +kernel

/-! ## A missing notification after snow removal -/

/-- A snow event's removal, placement, materials, and commencement are judged satisfactory; slush
is reported on a portion of the normally available movement area, which remains insufficiently
cleared for two carriers' aircraft; the first carrier is notified by an appropriate channel and
the notification is recorded; the time for the second runs out. -/
def snowDay : List Event :=
  [.raise event] ++ yes event [.removal, .placement, .materials, .commencement] ++
    [.raise slush] ++
    yes (short 1) [.recipient, .available, .insufficient] ++
    yes (short 2) [.recipient, .available, .insufficient] ++
    [.discharge (short 1)] ++ yes (short 1) [.channel, .content, .retention] ++
    [.lapse (short 2)]

/-- The execution is met; the notification of the first carrier, its channel, and its record are
met; the notification of the second carrier fails.  A notification without a judgment of its
channel leaves the channel unknown; a carrier that does not use the airport needs no
notification; the plan's notification procedure is a separate finding from the execution; an
execution without a judgment is pending while its event is due and unknown after it ends. -/
theorem missing_notification :
    check field .removal snowDay event event = .met ∧
    check field .commencement snowDay event event = .met ∧
    check field .notification snowDay (short 1) slush = .met ∧
    check field .channel snowDay (short 1) slush = .met ∧
    check field .disseminationRecord snowDay (short 1) slush = .met ∧
    check field .notification snowDay (short 2) slush = .failed ∧
    check field .notification (snowDay.take 12) (short 2) slush = .pending ∧
    check field .channel ([.raise slush] ++
      yes (short 1) [.recipient, .available, .insufficient] ++ [.discharge (short 1)]) (short 1) slush =
      .unknown ∧
    check field .notification ([.raise slush] ++
      [.judge (short 3) .recipient false, .lapse (short 3)]) (short 3) slush = .met ∧
    check field .element ([.judge notifying .present false] ++ snowDay) notifying notifying =
      .failed ∧
    check ⟨.yes, .no, .no⟩ .notification snowDay (short 2) slush = .met ∧
    check field .placement [.raise event] event event = .pending ∧
    check field .placement [.raise event, .discharge event] event event = .unknown := by
  decide +kernel

/-- A notification counts only after its report key's raise: a notification before the slush was
reported, and judgments before it, count for nothing, so the duty is pending once the slush is
reported.  A notification refers to a contamination or drift report with the same identifier and
second identifier 0.  A direct trigger on the notification makes its grades inconsistent. -/
theorem notification_report :
    check field .notification ([.discharge (short 1)] ++ yes (short 1) [.recipient,
      .insufficient] ++ [.raise slush] ++
      yes (short 1) [.recipient, .available, .insufficient]) (short 1) slush = .pending ∧
    fitsAfter .notification snowDay (short 1) slush = true ∧
    fitsAfter .notification snowDay (short 1) event = false ∧
    fitsAfter .notification snowDay (short 1) ⟨.lighting, 8, 0⟩ = false ∧
    fitsAfter .notification snowDay (short 1) ⟨.contaminant, 8, 5⟩ = false ∧
    fitsAfter .notification (snowDay ++ [.raise ⟨.contaminant, 8, 5⟩]) (short 1) slush = true ∧
    check field .notification (snowDay ++ [.raise ⟨.contaminant, 8, 5⟩]) (short 1) slush =
      .met ∧
    fitsAfter .collection [.raise ⟨.contaminant, 8, 5⟩] ⟨.contaminant, 8, 5⟩
      ⟨.contaminant, 8, 5⟩ = false ∧
    fitsAfter .channel snowDay (short 1) event = false ∧
    fitsAfter .disseminationRecord snowDay (short 1) event = false ∧
    check field .notification ([.raise (short 1)] ++ yes (short 1) [.recipient,
      .insufficient] ++ [.lapse (short 1)]) (short 1) slush = .inconsistent ∧
    check field .notification (snowDay ++ [.raise (short 1)]) (short 1) slush =
      .inconsistent := by
  decide +kernel

def bank : Key := ⟨.drift, 8, 0⟩

def bankDay : List Event :=
  [.raise bank, .judge bank .available true] ++
    yes (short 1) [.recipient, .available, .insufficient] ++
    yes (short 2) [.recipient, .insufficient] ++ [.judge (short 2) .available false] ++
    yes (short 3) [.recipient, .insufficient] ++
    [.lapse (short 1), .lapse (short 2), .lapse (short 3)]

theorem carrier_access :
    fitsAfter .notification bankDay (short 1) bank = true ∧
    check field .notification bankDay (short 1) bank = .failed ∧
    check field .notification bankDay (short 2) bank = .met ∧
    check field .notification bankDay (short 3) bank = .unknown := by
  decide +kernel

/-! ## A condition and its dissemination through the report key -/

/-- A contaminant is collected, judged in its category and affecting safe operations, and
disseminated to one carrier and not to another. -/
def iceDay : List Event :=
  [.raise ice] ++ yes ice [.category, .safety] ++ [.discharge ice] ++
    yes (iceTo 1) [.recipient] ++ [.discharge (iceTo 1)] ++
    yes (iceTo 1) [.channel, .content, .retention] ++
    yes (iceTo 2) [.recipient] ++ [.lapse (iceTo 2)]

/-- Collection, the first dissemination, its channel, and its record are met; the second
dissemination fails.  Conflicting safety judgments make collection and dissemination
inconsistent; a missing safety judgment leaves a lapsed dissemination unknown; a condition
judged not to affect safe operations needs no dissemination; a report key of another identifier
does not fit; a dissemination before its condition was reported counts for nothing; a late
dissemination still needs its channel; and a lighting failure is disseminated in the same
way. -/
theorem condition_dissemination :
    check field .collection iceDay ice ice = .met ∧
    check field .dissemination iceDay (iceTo 1) ice = .met ∧
    check field .channel iceDay (iceTo 1) ice = .met ∧
    check field .disseminationRecord iceDay (iceTo 1) ice = .met ∧
    check field .dissemination iceDay (iceTo 2) ice = .failed ∧
    check field .collection (iceDay ++ [.judge ice .safety false]) ice ice = .inconsistent ∧
    check field .dissemination (iceDay ++ [.judge ice .safety false]) (iceTo 2) ice =
      .inconsistent ∧
    check field .dissemination (iceDay.filter (· != .judge ice .safety true)) (iceTo 2) ice =
      .unknown ∧
    check field .dissemination ([.raise ice, .judge ice .category true, .judge ice .safety false,
      .judge (iceTo 2) .recipient true, .lapse (iceTo 2)]) (iceTo 2) ice = .met ∧
    fitsAfter .dissemination iceDay (iceTo 1) ice = true ∧
    fitsAfter .dissemination iceDay (iceTo 1) ⟨.contaminant, 9, 0⟩ = false ∧
    fitsAfter .dissemination iceDay (iceTo 1) ⟨.lighting, 6, 0⟩ = false ∧
    check field .collection (iceDay ++ [.raise ice]) ice ice = .inconsistent ∧
    check field .dissemination ([.discharge (iceTo 1), .raise ice] ++ yes ice [.category,
      .safety] ++ yes (iceTo 1) [.recipient]) (iceTo 1) ice = .pending ∧
    check field .channel (iceDay ++ [.discharge (iceTo 2), .judge (iceTo 2) .channel false])
      (iceTo 2) ice = .failed ∧
    check field .dissemination ([.raise lights] ++ yes lights [.category, .safety] ++
      yes (lightsTo 1) [.recipient] ++ [.lapse (lightsTo 1)]) (lightsTo 1) lights = .failed := by
  decide +kernel

/-! ## Each part of each scope -/

/-- A base history for each scope in which the finding fails, and the same history with one
judgment or fact of the scope changed, under which it is met or, for a conflicting judgment,
inconsistent: the recipient, the category, and
the safety of a dissemination; the category and safety of collection; the judgment that an event
is an accident or incident; the date of training; the action of a topic; the trigger, the
designation, and the airport's certificate for the execution of snow and ice control; the
designation of the plan; the portion's place in the normally available movement area, the
carrier's insufficient clearing, and the carrier's use of the airport for a notification; and the
retention of a dissemination record. -/
theorem isolated :
    check field .dissemination iceDay (iceTo 2) ice = .failed ∧
    check field .dissemination (iceDay ++ [.judge (iceTo 2) .recipient false]) (iceTo 2) ice =
      .inconsistent ∧
    check field .dissemination ([.raise ice] ++ yes ice [.safety] ++
      [.judge ice .category false] ++ yes (iceTo 2) [.recipient] ++ [.lapse (iceTo 2)])
      (iceTo 2) ice = .met ∧
    check field .dissemination ([.raise ice] ++ yes ice [.category] ++
      [.judge ice .safety false] ++ yes (iceTo 2) [.recipient] ++ [.lapse (iceTo 2)])
      (iceTo 2) ice = .met ∧
    check field .dissemination ([.raise ice] ++ yes ice [.category, .safety] ++
      [.judge (iceTo 2) .recipient false, .lapse (iceTo 2)]) (iceTo 2) ice = .met ∧
    check field .collection ([.raise ice] ++ yes ice [.category, .safety] ++ [.lapse ice]) ice
      ice = .failed ∧
    check field .collection ([.raise ice, .judge ice .category false, .judge ice .safety true,
      .lapse ice]) ice ice = .met ∧
    check field .collection ([.raise ice, .judge ice .category true, .judge ice .safety false,
      .lapse ice]) ice ice = .met ∧
    check field .inspection ([.raise incident, .judge incident .requires true,
      .lapse incident]) incident incident = .failed ∧
    check field .trainingRecord ([.raise lesson, .discharge lesson] ++ yes lesson [.dated] ++
      [.judge lesson .content false]) lesson lesson = .failed ∧
    check field .trainingRecord ([.raise lesson, .discharge lesson, .judge lesson .dated false,
      .judge lesson .content false]) lesson lesson = .met ∧
    check field .discrepancy ([.raise lesson, .discharge lesson,
      .judge lesson .discrepancy false]) lesson lesson = .failed ∧
    check field .discrepancy ([.raise lesson, .lapse lesson, .judge lesson .discrepancy false])
      lesson lesson = .met ∧
    check field .removal ([.raise event, .judge event .removal false]) event event = .failed ∧
    check field .removal [.judge event .removal false] event event = .met ∧
    check ⟨.yes, .no, .no⟩ .removal ([.raise event, .judge event .removal false]) event event =
      .met ∧
    check ⟨.no, .no, .yes⟩ .removal ([.raise event, .judge event .removal false]) event event =
      .met ∧
    check field .element [.judge notifying .present false] notifying notifying = .failed ∧
    check ⟨.yes, .no, .no⟩ .element [.judge notifying .present false] notifying notifying =
      .met ∧
    check field .notification ([.raise slush] ++
      yes (short 2) [.recipient, .available, .insufficient] ++ [.lapse (short 2)]) (short 2) slush =
      .failed ∧
    check field .notification ([.raise slush, .judge (short 2) .available false] ++
      yes (short 2) [.recipient, .insufficient] ++ [.lapse (short 2)]) (short 2) slush = .met ∧
    check field .notification ([.raise slush] ++
      yes (short 2) [.recipient, .available] ++ [.judge (short 2) .insufficient false, .lapse (short 2)])
      (short 2) slush = .met ∧
    check field .notification ([.raise slush] ++
      [.judge (short 2) .recipient false] ++ yes (short 2) [.available, .insufficient] ++
      [.lapse (short 2)]) (short 2) slush = .met ∧
    check field .disseminationRecord (iceDay.filter (· != .judge (iceTo 1) .retention true) ++
      [.judge (iceTo 1) .retention false]) (iceTo 1) ice = .failed := by
  decide +kernel

/-- An airport without a certificate under part 139. -/
def uncovered : Airport := ⟨.no, .no, .yes⟩

/-- Each finding that fails at the certificated `field` is met at an airport without a
certificate. -/
theorem certificate :
    check field .qualification [.judge member .qualified false] member member = .failed ∧
    check uncovered .qualification [.judge member .qualified false] member member = .met ∧
    check field .instruction [.raise lesson, .lapse lesson] lesson lesson = .failed ∧
    check uncovered .instruction [.raise lesson, .lapse lesson] lesson lesson = .met ∧
    check uncovered .discrepancy training lesson lesson = .met ∧
    check field .trainingRecord ([.raise lesson, .discharge lesson] ++ yes lesson [.dated] ++
      [.judge lesson .content false]) lesson lesson = .failed ∧
    check uncovered .trainingRecord ([.raise lesson, .discharge lesson] ++ yes lesson [.dated] ++
      [.judge lesson .content false]) lesson lesson = .met ∧
    check uncovered .element [.judge equipment .present false] equipment equipment = .met ∧
    check uncovered .collection ([.raise ice] ++ yes ice [.category, .safety] ++ [.lapse ice])
      ice ice = .met ∧
    check uncovered .dissemination iceDay (iceTo 2) ice = .met ∧
    check uncovered .notification snowDay (short 2) slush = .met := by
  decide +kernel

/-- A late action still needs its record, its topics, and its channel; and a judgment on an
action that comes before the action counts for nothing: a training date, a channel, and a topic
judged before the instruction or the dissemination leave their findings unknown. -/
theorem late_and_early :
    check field .trainingRecord ([.raise lesson, .lapse lesson, .discharge lesson] ++
      yes lesson [.dated] ++ [.judge lesson .content false]) lesson lesson = .failed ∧
    check field .disseminationRecord (iceDay ++ [.discharge (iceTo 2),
      .judge (iceTo 2) .content false]) (iceTo 2) ice = .failed ∧
    check field .trainingRecord ([.raise lesson] ++ yes lesson [.dated] ++
      [.discharge lesson, .judge lesson .content false, .judge lesson .retention true]) lesson
      lesson = .unknown ∧
    check field .channel ([.raise ice] ++ yes ice [.category, .safety] ++
      yes (iceTo 1) [.recipient, .channel] ++ [.discharge (iceTo 1)]) (iceTo 1) ice =
      .unknown ∧
    check field .familiarity ([.raise lesson] ++ yes lesson [.familiarity] ++
      [.discharge lesson]) lesson lesson = .unknown := by
  decide +kernel

/-! ## Irregular keys -/

/-- A second raise never hides a failure recorded before it, and a key's own later events never
make it fail: a lapsed day
raised again stays failed, and a notification that failed stays failed after a raise of its own
key, while a day inspected and then raised again and lapsed, a notification met and then raised
again and lapsed, and an instruction completed and then raised, completed, and judged to omit a
topic are inconsistent; a raise of a key without a trigger makes its grades inconsistent.  A
second inspection that an unchanged unusual condition requires has its own key. -/
theorem irregular_keys :
    check field .inspection [.raise day, .lapse day, .raise day] day day = .failed ∧
    check field .inspection [.raise day, .discharge day, .raise day, .lapse day] day day =
      .inconsistent ∧
    check field .notification (snowDay ++ [.raise slush, .lapse (short 1)]) (short 1) slush =
      .inconsistent ∧
    check field .discrepancy [.raise lesson, .discharge lesson, .raise lesson, .discharge lesson,
      .judge lesson .discrepancy false] lesson lesson = .inconsistent ∧
    check field .notification (snowDay ++ [.raise (short 2)]) (short 2) slush = .failed ∧
    check field .element [.raise equipment, .judge equipment .present true] equipment
      equipment = .inconsistent ∧
    check field .inspection ([.raise storm, .judge storm .requires true, .discharge storm,
      .raise ⟨.unusual, 12, 0⟩, .judge ⟨.unusual, 12, 0⟩ .requires true,
      .lapse ⟨.unusual, 12, 0⟩]) ⟨.unusual, 12, 0⟩ ⟨.unusual, 12, 0⟩ = .failed ∧
    check field .inspection ([.raise storm, .judge storm .requires true, .discharge storm,
      .raise ⟨.unusual, 12, 0⟩, .judge ⟨.unusual, 12, 0⟩ .requires true,
      .lapse ⟨.unusual, 12, 0⟩]) storm storm = .met := by
  decide +kernel

/-! ## Elements and the inventory -/

/-- An element is met on a judgment that it is provided, fails on a judgment that it is not,
and is unknown without one; it is inconsistent on both.  A requirement over an inventory is
failed when one key fails. -/
theorem elements :
    check field .element ([.judge equipment .present true]) equipment equipment = .met ∧
    check field .element ([.judge equipment .present false]) equipment equipment = .failed ∧
    check field .element [] equipment equipment = .unknown ∧
    check field .element ([.judge equipment .present true, .judge equipment .present false])
      equipment equipment = .inconsistent ∧
    Grade.worst [check field .inspection morning day day,
      check field .inspection (morning ++ [.lapse storm]) storm storm] = .failed := by
  decide +kernel

end Demos.ATC.Inspection.Cases
