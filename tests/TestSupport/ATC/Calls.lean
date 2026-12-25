import TestSupport.ATC.Ground
import Demos.ATC.Findings
import Demos.ATC.Readback
import Demos.ATC.SampleAge
import Demos.ATC.Shared
import Demos.ATC.ReopeningWords
import Demos.ATC.FacilityPlanWords
import Demos.ATC.RightOfWay
import Demos.ATC.TakeoffWeatherWords
import Demos.ATC.RunwayUse
import Demos.ATC.SpecialDutyWords
import Demos.ATC.ArrivalDutyWords
import Demos.ATC.RadarWakeWords
import Demos.ATC.Habitat
import Demos.ATC.MarkingWords
import Demos.ATC.ReliefWords
import Demos.ATC.Terminal
import Demos.ATC.OutageWords
import Demos.ATC.RescueWords
import Demos.ATC.Wildlife
import Demos.ATC.TowerWords
import Demos.ATC.InspectionWords
import Demos.ATC.Safeguards
import Demos.ATC.Fuel
import Demos.ATC.Emergency
import Demos.ATC.VehicleStopWords
import Demos.ATC.ApronWords
import Demos.ATC.Fleet
import Demos.ATC.Retention
import Demos.ATC.Facilities
import Demos.ATC.ConditionsWords
import Demos.ATC.Operator
import Demos.ATC.Journal
import Demos.ATC.LedgerWords
import Demos.ATC.Airspace
import Demos.ATC.ApproachWords
import Demos.ATC.Pilot
import Demos.ATC.Chronology
import Demos.ATC.Icing
import Demos.ATC.Radio
import Demos.ATC.Briefing
import Demos.ATC.Atis
import Demos.ATC.Pattern
import Demos.ATC.Instruction
import Demos.ATC.Service
import Demos.ATC.StatusLights
import Demos.ATC.Intensity
import Demos.ATC.ConvoyWords
import Demos.ATC.Lighting
import Demos.ATC.Display
import Demos.ATC.Wind
import Demos.ATC.Equipment
import Demos.ATC.Field
import Demos.ATC.Protection
import Demos.ATC.LaneWords
import Demos.ATC.Signals
import Demos.ATC.DepartWords
import Demos.ATC.Special
import Demos.ATC.Lahso
import Demos.ATC.ArrivalCheck
import Demos.ATC.Landing
import Demos.ATC.Lineup
import Demos.ATC.Vortex
import Demos.ATC.Conflict
import Demos.ATC.SpacingProof
import Demos.ATC.TaxiWords
import Demos.ATC.TaxiIssue
import Demos.ATC.IssuedStop

open Demos.ATC

namespace TestSupport.ATC

private class Apply (α : Type) where
  run : α → List UInt64 → Option (List UInt64)

private instance : Apply UInt64 where
  run x
    | [] => some [x]
    | _ => none

private instance [Apply α] : Apply (UInt64 × α) where
  run x args := (Apply.run x.2 args).map (x.1 :: ·)

private instance [Apply α] : Apply (UInt64 → α) where
  run f
    | a :: rest => Apply.run (f a) rest
    | [] => none

private instance [Apply α] : Apply (SpecialDuty.Delivery UInt64 → α) where
  run f
    | a :: b :: c :: d :: e :: g :: rest => Apply.run (f ⟨a,b,c,d,e,g⟩) rest
    | _ => none

private instance [Apply α] : Apply (SpecialDuty.Choice UInt64 → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance [Apply α] : Apply (SpecialDuty.Luaw → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance [Apply α] : Apply (SpecialDuty.NoteWords → α) where
  run f
    | t :: a :: b :: c :: d :: rest => Apply.run (f ⟨t,⟨a,b,c,d⟩⟩) rest
    | _ => none

private instance : Apply FacilityPlan.Reply1 where
  run r
    | [] => some [r.id, r.a]
    | _ => none

private instance : Apply FacilityPlan.Reply2 where
  run r
    | [] => some [r.id, r.a, r.b]
    | _ => none

private instance : Apply FacilityPlan.Reply3 where
  run r
    | [] => some [r.id, r.a, r.b, r.c]
    | _ => none

private instance : Apply FacilityPlan.Reply4 where
  run r
    | [] => some [r.id, r.a, r.b, r.c, r.d]
    | _ => none

private instance : Apply FacilityPlan.Reply5 where
  run r
    | [] => some [r.id, r.a, r.b, r.c, r.d, r.e]
    | _ => none

private instance : Apply Reopening.Reply where
  run r
    | [] => some [r.code, r.closed, r.version]
    | _ => none

private instance : Apply SpecialDuty.Reply where
  run r
    | [] => some [r.id, r.code]
    | _ => none

private instance : Apply SpecialDuty.FollowReply where
  run r
    | [] => some [r.id, r.code, r.state]
    | _ => none

private instance [Apply α] : Apply (Stream.Fields → α) where
  run f
    | a :: b :: c :: d :: e :: g :: h :: i :: j :: k :: rest =>
      Apply.run (f ⟨a,b,c,d,e,g,h,i,j,k⟩) rest
    | _ => none

private instance [Apply α] : Apply (Depart.Key → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance : Apply Depart.Grades where
  run f
    | [] => some [f.fresh, f.separation, f.outstanding, f.reason, f.need, f.safety,
        f.entry, f.authority, f.conflict]
    | _ => none

private instance [Apply α] : Apply (Lane.Clock → α) where
  run f
    | a :: b :: rest => Apply.run (f ⟨a,b⟩) rest
    | _ => none

private instance [Apply α] : Apply (Inspection.KeyWords → α) where
  run f := Apply.run (fun a b c => f ⟨a, b, c⟩)

private instance [Apply α] : Apply (Inspection.ValuesWords → α) where
  run f := Apply.run (fun a b c d e g h i j k l m n o p q r s t u v =>
    f ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v⟩)

private instance [Apply α] : Apply (Inspection.EvidenceWords → α) where
  run f := Apply.run (fun k v a b c d e => f ⟨k, v, a, b, c, d, e⟩)

private instance [Apply α] : Apply (Inspection.ActWords → α) where
  run f := Apply.run (fun t k p v => f ⟨t, k, p, v⟩)

private instance [Apply α] : Apply (Inspection.AirportWords → α) where
  run f := Apply.run (fun a b c => f ⟨a, b, c⟩)

private instance : Apply (Inspection.EvidenceWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance [Apply α] : Apply (Apron.ItemsWords → α) where
  run f := Apply.run (fun a b c d e g h i j k m => f ⟨a, b, c, d, e, g, h, i, j, k, m⟩)

private instance [Apply α] : Apply (Apron.PartiesWords → α) where
  run f := Apply.run (fun a b c d e g => f ⟨a, b, c, d, e, g⟩)

private instance [Apply α] : Apply (Apron.PlacesWords → α) where
  run f := Apply.run (fun a b c d e => f ⟨a, b, c, d, e⟩)

private instance [Apply α] : Apply (Apron.TermsWords → α) where
  run f := Apply.run (fun a b c => f ⟨a, b, c⟩)

private instance [Apply α] : Apply (Apron.GrantWords → α) where
  run f := Apply.run (fun a b c d e g h i j k m n => f ⟨a, b, c, d, e, g, h, i, j, k, m, n⟩)

private instance [Apply α] : Apply (Apron.AirportWords → α) where
  run f := Apply.run (fun a b c d e g h i j k m => f ⟨a, b, c, d, e, g, h, i, j, k, m⟩)

private instance [Apply α] : Apply (Apron.StatusWords → α) where
  run f := Apply.run (fun a b c d => f ⟨a, b, c, d⟩)

private instance [Apply α] : Apply (Apron.CellWords → α) where
  run f := Apply.run (fun a b c d e g h i j => f ⟨a, b, c, d, e, g, h, i, j⟩)

private instance [Apply α] : Apply (Apron.ActWords → α) where
  run f := Apply.run (fun a b c d e g => f ⟨a, b, c, d, e, g⟩)

private instance [Apply α] : Apply (Apron.EscortWords → α) where
  run f := Apply.run (fun a b c d => f ⟨a, b, c, d⟩)

private instance : Apply (Apron.StatusWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance : Apply (Apron.CellWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance : Apply (Apron.EscortWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance : Apply (Apron.FindingsWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance [Apply α] : Apply (Lane.StateWords → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance [Apply α] : Apply (Lane.ChoiceWords → α) where
  run f
    | a :: b :: rest => Apply.run (f ⟨a,b⟩) rest
    | _ => none

private instance [Apply α] : Apply (Lane.RequestWords → α) where
  run f
    | a :: b :: c :: d :: e :: g :: h :: i :: rest => Apply.run (f ⟨a,b,c,d,e,g,h,i⟩) rest
    | _ => none

private instance [Apply α] : Apply (Lane.EventWords → α) where
  run f
    | a :: b :: c :: rest => Apply.run (f ⟨a,b,c⟩) rest
    | _ => none

private instance : Apply (Lane.StateWords × UInt64) where
  run s
    | [] => some [s.1.closed, s.1.holder, s.1.side, s.1.intruded, s.2]
    | _ => none

private instance : Apply (Lane.ChoiceWords × UInt64) where
  run s
    | [] => some [s.1.id, s.1.side, s.2]
    | _ => none

private instance : Apply Approach.Out where
  run s
    | [] => some [s.state, s.code, s.failed, s.status]
    | _ => none

private instance [Apply α] : Apply (Approach.Key → α) where
  run f
    | a :: b :: c :: d :: e :: rest => Apply.run (f ⟨a,b,c,d,e⟩) rest
    | _ => none

private instance [Apply α] : Apply (Conditions.CondWords → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance [Apply α] : Apply (Conditions.ReportWords → α) where
  run f
    | a :: b :: c :: d :: e :: g :: rest => Apply.run (f ⟨a,b,c,d,e,g⟩) rest
    | _ => none

private instance [Apply α] : Apply (Conditions.RowWords → α) where
  run f
    | a :: b :: c :: d :: e :: g :: h :: i :: j :: k :: rest => Apply.run (f ⟨a,b,c,d,e,g,h,i,j,k⟩) rest
    | _ => none

private instance [Apply α] : Apply (Conditions.NoticeWords → α) where
  run f
    | a :: b :: c :: d :: e :: g :: rest => Apply.run (f ⟨a,b,c,d,e,g⟩) rest
    | _ => none

private instance [Apply α] : Apply (Conditions.AdvisoryWords → α) where
  run f
    | a :: b :: c :: rest => Apply.run (f ⟨a,b,c⟩) rest
    | _ => none

private instance [Apply α] : Apply (Conditions.PilotWords → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance : Apply Conditions.CondReply where
  run s
    | [] => some [s.id, s.code, s.words.version, s.words.pending, s.words.disordered, s.words.ever,
        s.disturb]
    | _ => none

private instance : Apply Conditions.RowReply where
  run s
    | [] => some [s.id, s.code, s.words.revision, s.words.version, s.words.outcome, s.words.start,
        s.words.stop, s.words.received, s.words.conflict, s.words.forward, s.words.current,
        s.words.unsettled]
    | _ => none

private instance : Apply Conditions.StatusReply where
  run s
    | [] => some [s.id, s.code, s.status]
    | _ => none

private instance : Apply Conditions.NoticeReply where
  run s
    | [] => some [s.id, s.code, s.words.received, s.words.copied, s.words.confirmed, s.words.relayed,
        s.words.unreachable, s.words.notam, s.copy, s.confirm, s.relay, s.notam]
    | _ => none

private instance : Apply Conditions.AdvisoryReply where
  run s
    | [] => some [s.id, s.code, s.words.opened, s.words.issued, s.words.earliest, s.status]
    | _ => none

private instance : Apply Conditions.PilotReply where
  run s
    | [] => some [s.id, s.code, s.words.stage, s.words.requested, s.words.improper, s.words.ownRisk,
        s.inform, s.deny, s.may, s.improper, s.ownRisk]
    | _ => none

private instance [Apply α] : Apply (Tower.SlotWords → α) where
  run f
    | a :: b :: c :: d :: e :: g :: h :: i :: j :: k :: l :: m :: n :: o :: p :: q :: r ::
        s :: t :: u :: v :: rest =>
      Apply.run (f ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v⟩) rest
    | _ => none

private instance : Apply Tower.SlotReply where
  run s
    | [] =>
      let w := s.words
      some [s.id, s.code, w.opened, w.entered, w.clear, w.completed, w.cancelled,
        w.acknowledged, w.stopped, w.reported, w.occupying, w.seen, w.located, w.responsible,
        w.transferred, w.controller, w.uncertain, w.contested, w.judged, w.freshLocated,
        w.freshResponsible, w.known, w.granted]
    | _ => none

private instance : Apply Tower.PeriodReply where
  run s
    | [] => some [s.id, s.code, s.mode, s.recovered]
    | _ => none

private instance : Apply Tower.SurveyReply where
  run s
    | [] => some [s.id, s.code, s.disputed, s.occupied, s.held]
    | _ => none

private instance : Apply Tower.ReplyWords where
  run s
    | [] => some [s.id, s.code, s.status, s.free, s.unheld, s.granted]
    | _ => none

private instance [Apply α] : Apply (Relief.Setup → α) where
  run f := Apply.run (fun a b => f ⟨a, b⟩)

private instance [Apply α] : Apply (Relief.JudgmentsWords → α) where
  run f := Apply.run (fun a b c d e g h i j k l m n => f ⟨a, b, c, d, e, g, h, i, j, k, l, m, n⟩)

private instance [Apply α] : Apply (Relief.MarksWords → α) where
  run f := Apply.run (fun a b c d e g h i j k l m n o p q r =>
    f ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, q, r⟩)

private instance [Apply α] : Apply (Relief.AfterWords → α) where
  run f := Apply.run (fun a b c d e g h i j k l m n o p =>
    f ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p⟩)

private instance [Apply α] : Apply (Relief.EpisodeWords → α) where
  run f := Apply.run (fun a b c d e => f ⟨a, b, c, d, e⟩)

private instance [Apply α] : Apply (Relief.QuestionWords → α) where
  run f := Apply.run (fun a b c d e g => f ⟨a, b, c, d, e, g⟩)

private instance [Apply α] : Apply (Relief.ActWords → α) where
  run f := Apply.run (fun a b c d e g h => f ⟨a, b, c, d, e, g, h⟩)

private instance : Apply (Relief.EpisodeWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance : Apply (Relief.QuestionWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance [Apply α] : Apply (Marking.StateWords → α) where
  run f := Apply.run (fun a b c => f ⟨a, b, c⟩)

private instance [Apply α] : Apply (Marking.QueryWords → α) where
  run f := Apply.run (fun a b c d e g => f ⟨a, b, c, d, e, g⟩)

private instance [Apply α] : Apply (Marking.ReportWords → α) where
  run f := Apply.run (fun a b c d e g h => f ⟨a, b, c, d, e, g, h⟩)

private instance : Apply Marking.ObserveReply where
  run r
    | [] => some [r.id, r.code, r.state.inverted, r.state.sure, r.state.possible]
    | _ => none

private instance : Apply Marking.ConcludeReply where
  run r
    | [] => some [r.id, r.code, r.status]
    | _ => none

private instance : Apply (RadarWake.FindingsWords × UInt64) where
  run s
    | [] => some (s.1.list ++ [s.2])
    | _ => none

private instance [Apply α] : Apply (Shared.Slot → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance : Apply Shared.Slot where
  run s
    | [] => some [s.tag, s.episode, s.aircraft, s.operation]
    | _ => none

private instance [Apply α] : Apply (Taxi.Words → α) where
  run fn
    | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: rest =>
      Apply.run (fn ⟨a,b,c,d,e,f,g,h,i,j,k⟩) rest
    | _ => none

private instance [Apply α] : Apply (Taxi.Lookup → α) where
  run fn
    | a :: b :: c :: d :: e :: f :: g :: rest =>
      Apply.run (fn ⟨a,b,c,d,e,f,g⟩) rest
    | _ => none

private instance [Apply α] : Apply (Taxi.Entry → α) where
  run fn
    | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l ::
        m :: n :: o :: p :: q :: r :: rest =>
      Apply.run (fn ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r⟩) rest
    | _ => none

private instance [Apply α] : Apply (Taxi.Issue → α) where
  run fn
    | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l ::
        m :: n :: o :: p :: q :: r :: s :: t :: u :: v :: w :: x ::
        y :: rest =>
      Apply.run (fn ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y⟩) rest
    | _ => none

private instance : Apply (Taxi.Words × UInt64) where
  run out
    | [] =>
      let w := out.1
      some [w.number, w.taken, w.present, w.crossed, w.due, w.dueRevision, w.dueOrdinal,
        w.clock, w.count, w.verdict, w.index, out.2]
    | _ => none

private def dispatch (program name : String) : List UInt64 → Option (List UInt64) :=
  match program, name with
  | "Shared", "shared" => Apply.run Shared.shared
  | "Control", "criteria" => Apply.run Transfer.criteria
  | "Control", "handoff" => Apply.run Transfer.handoff
  | "Control", "readback" => Apply.run Readback.readback
  | "Findings", "deadline" => Apply.run Findings.deadline
  | "Findings", "combine" => Apply.run Findings.combine
  | "Findings", "requireRow" => Apply.run Findings.requireRow
  | "Footprint", "sampleAge" => Apply.run Footprint.sampleAge
  | "Footprint", "footprint" => Apply.run Footprint.footprint
  | "Issued", "observe" => Apply.run Issued.observe
  | "Issued", "unresolved" => Apply.run Issued.unresolved
  | "Issued", "strip" => Apply.run Issued.strip
  | "Issued", "closeStop" => Apply.run Issued.closeStop
  | "Taxi", "taxi" => Apply.run Taxi.taxi
  | "Taxi", "issue" => Apply.run Taxi.issue
  | "Spacing", "srs" => Apply.run Spacing.srs
  | "Spacing", "same" => Apply.run Spacing.same
  | "Spacing", "converge" => Apply.run Spacing.converge
  | "Spacing", "paths" => Apply.run Spacing.paths
  | "Vortex", "geometry" => Apply.run Vortex.geometry
  | "Vortex", "seconds" => Apply.run Vortex.seconds
  | "Vortex", "elapsed" => Apply.run Vortex.elapsed
  | "Vortex", "exception" => Apply.run Vortex.exception
  | "Conflict", "approach" => Apply.run Conflict.approach
  | "Conflict", "elapsed" => Apply.run Vortex.elapsed
  | "Conflict", "reading" => Apply.run Conflict.reading
  | "Conflict", "start" => Apply.run Conflict.start
  | "Conflict", "gather" => Apply.run Conflict.gather
  | "Conflict", "either" => Apply.run Conflict.either
  | "Lineup", "coexist" => Apply.run Lineup.coexist
  | "Lineup", "point" => Apply.run Lineup.point
  | "Lineup", "afterDark" => Apply.run Lineup.afterDark
  | "Lineup", "concurrent" => Apply.run Lineup.concurrent
  | "Lineup", "intersect" => Apply.run Lineup.intersect
  | "Lineup", "traffic" => Apply.run Lineup.traffic
  | "Lineup", "closest" => Apply.run Lineup.closest
  | "Lineup", "adviseArrival" => Apply.run Lineup.adviseArrival
  | "Lineup", "amend" => Apply.run Lineup.amend
  | "Lineup", "additional" => Apply.run Lineup.additional
  | "Lineup", "location" => Apply.run Lineup.location
  | "Lineup", "lengthWords" => Apply.run Lineup.lengthWords
  | "Lineup", "priorCrossing" => Apply.run Lineup.priorCrossing
  | "Lineup", "delay" => Apply.run Lineup.delay
  | "Lineup", "rolling" => Apply.run Lineup.rolling
  | "Lineup", "holdForWake" => Apply.run Lineup.holdForWake
  | "Landing", "threshold" => Apply.run Landing.threshold
  | "Landing", "intersecting" => Apply.run Landing.intersecting
  | "Landing", "anticipate" => Apply.run Landing.anticipate
  | "Landing", "inform" => Apply.run Landing.inform
  | "Landing", "alignment" => Apply.run Landing.alignment
  | "Landing", "unseen" => Apply.run Landing.unseen
  | "Landing", "turnoff" => Apply.run Landing.turnoff
  | "Landing", "localTaxi" => Apply.run Landing.localTaxi
  | "Landing", "junction" => Apply.run Landing.junction
  | "Landing", "request" => Apply.run Landing.request
  | "Landing", "low" => Apply.run Landing.low
  | "Arrival", "observe" => Apply.run Arrival.observe
  | "Arrival", "assess" => Apply.run Arrival.assess
  | "Lahso", "lengthTest" => Apply.run Lahso.lengthTest
  | "Lahso", "longDistance" => Apply.run Lahso.longDistance
  | "Lahso", "configuration" => Apply.run Lahso.configuration
  | "Lahso", "geometry" => Apply.run Lahso.geometry
  | "Lahso", "condition" => Apply.run Lahso.condition
  | "Lahso", "wind" => Apply.run Lahso.wind
  | "Lahso", "resume" => Apply.run Lahso.resume
  | "Lahso", "guidance" => Apply.run Lahso.guidance
  | "Lahso", "weather" => Apply.run Lahso.weather
  | "Lahso", "point" => Apply.run Lahso.point
  | "Lahso", "bar" => Apply.run Lahso.bar
  | "Lahso", "broadcast" => Apply.run Lahso.broadcast
  | "Lahso", "crew" => Apply.run Lahso.crew
  | "Lahso", "announcement" => Apply.run Lahso.announcement
  | "Lahso", "lesser" => Apply.run Lahso.lesser
  | "Lahso", "traffic" => Apply.run Lahso.traffic
  | "Lahso", "crossing" => Apply.run Lahso.crossing
  | "Special", "taxi" => Apply.run Special.taxi
  | "Special", "proximity" => Apply.run Special.proximity
  | "Special", "permission" => Apply.run Special.permission
  | "Special", "downwind" => Apply.run Special.downwind
  | "Special", "pad" => Apply.run Special.pad
  | "Special", "simultaneous" => Apply.run Special.simultaneous
  | "Special", "waterDeparture" => Apply.run Special.waterDeparture
  | "Special", "waterArrival" => Apply.run Special.waterArrival
  | "Depart", "depart" => Apply.run Depart.depart
  | "Signals", "meaningOf" => Apply.run Signals.meaningOf
  | "Signals", "communication" => Apply.run Signals.communication
  | "Signals", "warning" => Apply.run Signals.warning
  | "Signals", "acknowledge" => Apply.run Signals.acknowledge
  | "Signals", "position" => Apply.run Signals.position
  | "Signals", "scan" => Apply.run Signals.scan
  | "Signals", "designation" => Apply.run Signals.designation
  | "Signals", "alignment" => Apply.run Signals.alignment
  | "Signals", "priority" => Apply.run Signals.priority
  | "Signals", "preference" => Apply.run Signals.preference
  | "Signals", "stol" => Apply.run Signals.stol
  | "Signals", "lengthReport" => Apply.run Signals.lengthReport
  | "Signals", "tailwind" => Apply.run Signals.tailwind
  | "Lane", "pickStep" => Apply.run Lane.pickStep
  | "Lane", "currentBlocker" => Apply.run Lane.currentBlocker
  | "Lane", "grant" => Apply.run Lane.grant
  | "Lane", "event" => Apply.run Lane.event
  | "Protection", "power" => Apply.run Protection.power
  | "Protection", "hold" => Apply.run Protection.hold
  | "Protection", "traffic" => Apply.run Protection.traffic
  | "Protection", "integrity" => Apply.run Protection.integrity
  | "Protection", "glide" => Apply.run Protection.glide
  | "Protection", "localizer" => Apply.run Protection.localizer
  | "Protection", "inner" => Apply.run Protection.inner
  | "Protection", "advisory" => Apply.run Protection.advisory
  | "Protection", "axis" => Apply.run Protection.axis
  | "Protection", "pofz" => Apply.run Protection.pofz
  | "Protection", "ocs" => Apply.run Protection.ocs
  | "Protection", "missed" => Apply.run Protection.missed
  | "Field", "codes" => Apply.run Field.codes
  | "Field", "broadcast" => Apply.run Field.broadcast
  | "Field", "update" => Apply.run Field.update
  | "Field", "ficon" => Apply.run Field.ficon
  | "Field", "accumulation" => Apply.run Field.accumulation
  | "Field", "closedIls" => Apply.run Field.closedIls
  | "Field", "classify" => Apply.run Field.classify
  | "Field", "braking" => Apply.run Field.braking
  | "Field", "reading" => Apply.run Field.reading
  | "Field", "brakeAtis" => Apply.run Field.brakeAtis
  | "Field", "latest" => Apply.run Field.latest
  | "Field", "weight" => Apply.run Field.weight
  | "Field", "operatorNotice" => Apply.run Field.operatorNotice
  | "Equipment", "raised" => Apply.run Equipment.raised
  | "Equipment", "endChoice" => Apply.run Equipment.endChoice
  | "Equipment", "remain" => Apply.run Equipment.remain
  | "Equipment", "cable" => Apply.run Equipment.cable
  | "Equipment", "indication" => Apply.run Equipment.indication
  | "Equipment", "availability" => Apply.run Equipment.availability
  | "Equipment", "alarm" => Apply.run Equipment.alarm
  | "Equipment", "monitor" => Apply.run Equipment.monitor
  | "Equipment", "visible" => Apply.run Equipment.visible
  | "Equipment", "unreliable" => Apply.run Equipment.unreliable
  | "Wind", "bulletin" => Apply.run Wind.bulletin
  | "Wind", "direct" => Apply.run Wind.direct
  | "Wind", "boundary" => Apply.run Wind.boundary
  | "Wind", "specific" => Apply.run Wind.specific
  | "Wind", "ribbon" => Apply.run Wind.ribbon
  | "Wind", "oriented" => Apply.run Wind.oriented
  | "Wind", "line" => Apply.run Wind.line
  | "Wind", "outage" => Apply.run Wind.outage
  | "Wind", "instruction" => Apply.run Wind.instruction
  | "Wind", "other" => Apply.run Wind.other
  | "Wind", "resume" => Apply.run Wind.resume
  | "Display", "overlap" => Apply.run Display.overlap
  | "Display", "indicator" => Apply.run Display.indicator
  | "Display", "purpose" => Apply.run Display.purpose
  | "Display", "brief" => Apply.run Display.brief
  | "Display", "augment" => Apply.run Display.augment
  | "Display", "continuous" => Apply.run Display.continuous
  | "Display", "identify" => Apply.run Display.identify
  | "Display", "spurious" => Apply.run Display.spurious
  | "Display", "suppress" => Apply.run Display.suppress
  | "Display", "recorded" => Apply.run Display.recorded
  | "Display", "heading" => Apply.run Display.heading
  | "Display", "unidentified" => Apply.run Display.unidentified
  | "Display", "assess" => Apply.run Display.assess
  | "Display", "airborne" => Apply.run Display.airborne
  | "Display", "taxiway" => Apply.run Display.taxiway
  | "Display", "paired" => Apply.run Display.paired
  | "Display", "response" => Apply.run Display.response
  | "Lighting", "emergency" => Apply.run Lighting.emergency
  | "Lighting", "missing" => Apply.run Lighting.missing
  | "Lighting", "reil" => Apply.run Lighting.reil
  | "Lighting", "slope" => Apply.run Lighting.slope
  | "Lighting", "approach" => Apply.run Lighting.approach
  | "Lighting", "flash" => Apply.run Lighting.flash
  | "Lighting", "changeover" => Apply.run Lighting.changeover
  | "Lighting", "edge" => Apply.run Lighting.edge
  | "Lighting", "closure" => Apply.run Lighting.closure
  | "Lighting", "edgeChange" => Apply.run Lighting.edgeChange
  | "Lighting", "inform" => Apply.run Lighting.inform
  | "Lighting", "turnoff" => Apply.run Lighting.turnoff
  | "Lighting", "fixed" => Apply.run Lighting.fixed
  | "Convoy", "observe" => Apply.run Convoy.Words.observe
  | "Convoy", "findings" => Apply.run Convoy.Words.findings
  | "Convoy", "start" => Apply.run Convoy.Words.start
  | "Convoy", "tally" => Apply.run Convoy.Words.tally
  | "Convoy", "verdict" => Apply.run Convoy.Words.verdict
  | "Convoy", "details" => Apply.run Convoy.Words.details
  | "Intensity", "three" => Apply.run Intensity.three
  | "Intensity", "slope" => Apply.run Intensity.slope
  | "Intensity", "path" => Apply.run Intensity.path
  | "Intensity", "als" => Apply.run Intensity.als
  | "Intensity", "rail" => Apply.run Intensity.rail
  | "Intensity", "unstaffed" => Apply.run Intensity.unstaffed
  | "Intensity", "high" => Apply.run Intensity.high
  | "Intensity", "medium" => Apply.run Intensity.medium
  | "Intensity", "taxi" => Apply.run Intensity.taxi
  | "Intensity", "exceptional" => Apply.run Intensity.exceptional
  | "StatusLights", "current" => Apply.run StatusLights.current
  | "StatusLights", "scan" => Apply.run StatusLights.scan
  | "StatusLights", "shutdown" => Apply.run StatusLights.shutdown
  | "StatusLights", "reissue" => Apply.run StatusLights.reissue
  | "StatusLights", "operational" => Apply.run StatusLights.operational
  | "StatusLights", "requested" => Apply.run StatusLights.requested
  | "Service", "avoid" => Apply.run Service.avoid
  | "Service", "emergency" => Apply.run Service.emergency
  | "Service", "monitoring" => Apply.run Service.monitoring
  | "Service", "assist" => Apply.run Service.assist
  | "Service", "basis" => Apply.run Service.basis
  | "Service", "preventive" => Apply.run Service.preventive
  | "Service", "traffic" => Apply.run Service.traffic
  | "Service", "abnormal" => Apply.run Service.abnormal
  | "Service", "speed" => Apply.run Service.speed
  | "Service", "maneuver" => Apply.run Service.maneuver
  | "Service", "crossing" => Apply.run Service.crossing
  | "Service", "contact" => Apply.run Service.contact
  | "Service", "outside" => Apply.run Service.outside
  | "Service", "ash" => Apply.run Service.ash
  | "Service", "tarmac" => Apply.run Service.tarmac
  | "Instruction", "authority" => Apply.run Instruction.authority
  | "Instruction", "completion" => Apply.run Instruction.completion
  | "Instruction", "frequency" => Apply.run Instruction.frequency
  | "Instruction", "activation" => Apply.run Instruction.activation
  | "Instruction", "exchange" => Apply.run Instruction.exchange
  | "Instruction", "method" => Apply.run Instruction.method
  | "Instruction", "follow" => Apply.run Instruction.follow
  | "Instruction", "condition" => Apply.run Instruction.condition
  | "Instruction", "checks" => Apply.run Instruction.checks
  | "Instruction", "prefixType" => Apply.run Instruction.prefixType
  | "Instruction", "lengthDue" => Apply.run Instruction.lengthDue
  | "Instruction", "distance" => Apply.run Instruction.distance
  | "Instruction", "fullLength" => Apply.run Instruction.fullLength
  | "Instruction", "route" => Apply.run Instruction.route
  | "Instruction", "limit" => Apply.run Instruction.limit
  | "Instruction", "afterCrossing" => Apply.run Instruction.afterCrossing
  | "Instruction", "progressive" => Apply.run Instruction.progressive
  | "Instruction", "urgency" => Apply.run Instruction.urgency
  | "Instruction", "approachHold" => Apply.run Instruction.approachHold
  | "Instruction", "power" => Apply.run Instruction.power
  | "Instruction", "wash" => Apply.run Instruction.wash
  | "Instruction", "proximity" => Apply.run Instruction.proximity
  | "Pattern", "phase" => Apply.run Pattern.phase
  | "Pattern", "sequenceRule" => Apply.run Pattern.sequenceRule
  | "Pattern", "optionUse" => Apply.run Pattern.optionUse
  | "Pattern", "weather" => Apply.run Pattern.weather
  | "Pattern", "communication" => Apply.run Pattern.communication
  | "Pattern", "sameDirection" => Apply.run Pattern.sameDirection
  | "Pattern", "opposite" => Apply.run Pattern.opposite
  | "Pattern", "restricted" => Apply.run Pattern.restricted
  | "Pattern", "closedTraffic" => Apply.run Pattern.closedTraffic
  | "Pattern", "overhead" => Apply.run Pattern.overhead
  | "Pattern", "overheadBreak" => Apply.run Pattern.overheadBreak
  | "Pattern", "overheadFlight" => Apply.run Pattern.overheadFlight
  | "Pattern", "practice" => Apply.run Pattern.practice
  | "Pattern", "reports" => Apply.run Pattern.reports
  | "Atis", "letter" => Apply.run Atis.letter
  | "Atis", "recording" => Apply.run Atis.recording
  | "Atis", "replaceMessage" => Apply.run Atis.replaceMessage
  | "Atis", "update" => Apply.run Atis.update
  | "Atis", "confirm" => Apply.run Atis.confirm
  | "Atis", "direct" => Apply.run Atis.direct
  | "Atis", "item" => Apply.run Atis.item
  | "Atis", "rapidChange" => Apply.run Atis.rapidChange
  | "Atis", "sky" => Apply.run Atis.sky
  | "Atis", "runways" => Apply.run Atis.runways
  | "Atis", "shortened" => Apply.run Atis.shortened
  | "Atis", "reminder" => Apply.run Atis.reminder
  | "Atis", "issueInfo" => Apply.run Atis.issueInfo
  | "Atis", "illumination" => Apply.run Atis.illumination
  | "Atis", "alert" => Apply.run Atis.alert
  | "Briefing", "source" => Apply.run Briefing.source
  | "Briefing", "altimeter" => Apply.run Briefing.altimeter
  | "Briefing", "outbound" => Apply.run Briefing.outbound
  | "Briefing", "inbound" => Apply.run Briefing.inbound
  | "Briefing", "falling" => Apply.run Briefing.falling
  | "Briefing", "obtain" => Apply.run Briefing.obtain
  | "Briefing", "windSource" => Apply.run Briefing.windSource
  | "Briefing", "timeRequest" => Apply.run Briefing.timeRequest
  | "Briefing", "outWeather" => Apply.run Briefing.outWeather
  | "Briefing", "density" => Apply.run Briefing.density
  | "Briefing", "taxiRoute" => Apply.run Briefing.taxiRoute
  | "Briefing", "shortNotice" => Apply.run Briefing.shortNotice
  | "Briefing", "gateTime" => Apply.run Briefing.gateTime
  | "Briefing", "startup" => Apply.run Briefing.startup
  | "Briefing", "delayArea" => Apply.run Briefing.delayArea
  | "Briefing", "ended" => Apply.run Briefing.ended
  | "Briefing", "frequency" => Apply.run Briefing.frequency
  | "Briefing", "milChange" => Apply.run Briefing.milChange
  | "Briefing", "urgent" => Apply.run Briefing.urgent
  | "Briefing", "formation" => Apply.run Briefing.formation
  | "Briefing", "contact" => Apply.run Briefing.contact
  | "Briefing", "radio" => Apply.run Briefing.radio
  | "Briefing", "clearance" => Apply.run Briefing.clearance
  | "Briefing", "finalTraffic" => Apply.run Briefing.finalTraffic
  | "Briefing", "pattern" => Apply.run Briefing.pattern
  | "Briefing", "extraInfo" => Apply.run Briefing.extraInfo
  | "Briefing", "fix" => Apply.run Briefing.fix
  | "Briefing", "inWeather" => Apply.run Briefing.inWeather
  | "Briefing", "forwardInfo" => Apply.run Briefing.forwardInfo
  | "Briefing", "changed" => Apply.run Briefing.changed
  | "Radio", "destination" => Apply.run Radio.destination
  | "Radio", "frequency" => Apply.run Radio.frequency
  | "Radio", "timing" => Apply.run Radio.timing
  | "Radio", "voice" => Apply.run Radio.voice
  | "Radio", "monitor" => Apply.run Radio.monitor
  | "Radio", "retained" => Apply.run Radio.retained
  | "Radio", "relay" => Apply.run Radio.relay
  | "Radio", "remain" => Apply.run Radio.remain
  | "Radio", "response" => Apply.run Radio.response
  | "Radio", "message" => Apply.run Radio.message
  | "Radio", "immediateMessage" => Apply.run Radio.immediateMessage
  | "Radio", "abbreviation" => Apply.run Radio.abbreviation
  | "Radio", "weight" => Apply.run Radio.weight
  | "Radio", "distinguish" => Apply.run Radio.distinguish
  | "Radio", "supervisor" => Apply.run Radio.supervisor
  | "Radio", "identity" => Apply.run Radio.identity
  | "Radio", "registration" => Apply.run Radio.registration
  | "Radio", "carrier" => Apply.run Radio.carrier
  | "Radio", "foreignRegistry" => Apply.run Radio.foreignRegistry
  | "Radio", "foreignService" => Apply.run Radio.foreignService
  | "Radio", "taxiId" => Apply.run Radio.taxiId
  | "Radio", "ambulance" => Apply.run Radio.ambulance
  | "Radio", "pilotName" => Apply.run Radio.pilotName
  | "Radio", "assignment" => Apply.run Radio.assignment
  | "Radio", "associate" => Apply.run Radio.associate
  | "Radio", "markings" => Apply.run Radio.markings
  | "Icing", "hazard" => Apply.run Icing.hazard
  | "Icing", "adhering" => Apply.run Icing.adhering
  | "Icing", "route" => Apply.run Icing.route
  | "Icing", "program" => Apply.run Icing.program
  | "Icing", "personnel" => Apply.run Icing.personnel
  | "Icing", "ordinary" => Apply.run Icing.ordinary
  | "Icing", "inspection" => Apply.run Icing.inspection
  | "Icing", "maximum" => Apply.run Icing.maximum
  | "Chronology", "possible" => Apply.run Chronology.possible
  | "Chronology", "assignable" => Apply.run Chronology.assignable
  | "Pilot", "identifies" => Apply.run Pilot.identifies
  | "Pilot", "clearance" => Apply.run Pilot.clearance
  | "Pilot", "deviation" => Apply.run Pilot.deviation
  | "Pilot", "clarify" => Apply.run Pilot.clarify
  | "Pilot", "instruction" => Apply.run Pilot.instruction
  | "Pilot", "notify" => Apply.run Pilot.notify
  | "Pilot", "priority" => Apply.run Pilot.priority
  | "Pilot", "radar" => Apply.run Pilot.radar
  | "Pilot", "cancelPlan" => Apply.run Pilot.cancelPlan
  | "Pilot", "immediate" => Apply.run Pilot.immediate
  | "Pilot", "written" => Apply.run Pilot.written
  | "Pilot", "care" => Apply.run Pilot.care
  | "Pilot", "preflight" => Apply.run Pilot.preflight
  | "Pilot", "distance" => Apply.run Pilot.distance
  | "Pilot", "duties" => Apply.run Pilot.duties
  | "Pilot", "distraction" => Apply.run Pilot.distraction
  | "Pilot", "devices" => Apply.run Pilot.devices
  | "Approach", "approach" => Apply.run Approach.approach
  | "Airspace", "inbound" => Apply.run Airspace.inbound
  | "Airspace", "outbound" => Apply.run Airspace.outbound
  | "Airspace", "towerContact" => Apply.run Airspace.towerContact
  | "Airspace", "lost" => Apply.run Airspace.lost
  | "Airspace", "instrument" => Apply.run Airspace.instrument
  | "Airspace", "untowered" => Apply.run Airspace.untowered
  | "Airspace", "flaps" => Apply.run Airspace.flaps
  | "Airspace", "pattern" => Apply.run Airspace.pattern
  | "Airspace", "airplaneEntry" => Apply.run Airspace.airplaneEntry
  | "Airspace", "glide" => Apply.run Airspace.glide
  | "Airspace", "slope" => Apply.run Airspace.slope
  | "Airspace", "approach" => Apply.run Airspace.approach
  | "Airspace", "climb" => Apply.run Airspace.climb
  | "Airspace", "noise" => Apply.run Airspace.noise
  | "Airspace", "deviation" => Apply.run Airspace.deviation
  | "Airspace", "bravo" => Apply.run Airspace.bravo
  | "Airspace", "floorRule" => Apply.run Airspace.floorRule
  | "Airspace", "pilot" => Apply.run Airspace.pilot
  | "Airspace", "navigation" => Apply.run Airspace.navigation
  | "Airspace", "radio" => Apply.run Airspace.radio
  | "Airspace", "surveillance" => Apply.run Airspace.surveillance
  | "Ledger", "observe" => Apply.run Ledger.Words.observe
  | "Ledger", "gather" => Apply.run Ledger.Words.gather
  | "Ledger", "start" => Apply.run Ledger.Words.start
  | "Ledger", "tally" => Apply.run Ledger.Words.tally
  | "Ledger", "propose" => Apply.run Ledger.Words.propose
  | "Ledger", "reconcile" => Apply.run Ledger.Words.reconcile
  | "Journal", "feed" => Apply.run Journal.feed
  | "Journal", "verdict" => Apply.run Journal.verdict
  | "Operator", "staffing" => Apply.run Operator.staffing
  | "Operator", "training" => Apply.run Operator.training
  | "Operator", "curriculum" => Apply.run Operator.curriculum
  | "Operator", "communications" => Apply.run Operator.communications
  | "Operator", "specialties" => Apply.run Operator.specialties
  | "Operator", "trainingRecord" => Apply.run Operator.trainingRecord
  | "Operator", "delegation" => Apply.run Operator.delegation
  | "Operator", "mainCone" => Apply.run Operator.mainCone
  | "Operator", "supplement" => Apply.run Operator.supplement
  | "Operator", "patternMarkers" => Apply.run Operator.patternMarkers
  | "Conditions", "condition" => Apply.run Conditions.condition
  | "Conditions", "report" => Apply.run Conditions.report
  | "Conditions", "disturb" => Apply.run Conditions.disturb
  | "Conditions", "status" => Apply.run Conditions.status
  | "Conditions", "notice" => Apply.run Conditions.notice
  | "Conditions", "advisory" => Apply.run Conditions.advisory
  | "Conditions", "pilot" => Apply.run Conditions.pilot
  | "Conditions", "decision" => Apply.run Conditions.decision
  | "Facilities", "care" => Apply.run Facilities.care
  | "Facilities", "edge" => Apply.run Facilities.edge
  | "Facilities", "hole" => Apply.run Facilities.hole
  | "Facilities", "paving" => Apply.run Facilities.paving
  | "Facilities", "material" => Apply.run Facilities.material
  | "Facilities", "slope" => Apply.run Facilities.slope
  | "Facilities", "unpaved" => Apply.run Facilities.unpaved
  | "Facilities", "depression" => Apply.run Facilities.depression
  | "Facilities", "dimension" => Apply.run Facilities.dimension
  | "Facilities", "safetyArea" => Apply.run Facilities.safetyArea
  | "Facilities", "fixture" => Apply.run Facilities.fixture
  | "Facilities", "marking" => Apply.run Facilities.marking
  | "Facilities", "signs" => Apply.run Facilities.signs
  | "Facilities", "signLight" => Apply.run Facilities.signLight
  | "Facilities", "illumination" => Apply.run Facilities.illumination
  | "Facilities", "taxiLights" => Apply.run Facilities.taxiLights
  | "Facilities", "lights" => Apply.run Facilities.lights
  | "Facilities", "upkeep" => Apply.run Facilities.upkeep
  | "Facilities", "interference" => Apply.run Facilities.interference
  | "Retention", "retention" => Apply.run Retention.retention
  | "Fleet", "carrierPeriod" => Apply.run Fleet.carrierPeriod
  | "Fleet", "lengthGroup" => Apply.run Fleet.lengthGroup
  | "Fleet", "average" => Apply.run Fleet.average
  | "Fleet", "ordinary" => Apply.run Fleet.ordinary
  | "Fleet", "classThree" => Apply.run Fleet.classThree
  | "Fleet", "groupA" => Apply.run Fleet.groupA
  | "Fleet", "groupB" => Apply.run Fleet.groupB
  | "Fleet", "complement" => Apply.run Fleet.complement
  | "Fleet", "turret" => Apply.run Fleet.turret
  | "Fleet", "agentRate" => Apply.run Fleet.agentRate
  | "Fleet", "substitution" => Apply.run Fleet.substitution
  | "Fleet", "foam" => Apply.run Fleet.foam
  | "Fleet", "communications" => Apply.run Fleet.communications
  | "Fleet", "identification" => Apply.run Fleet.identification
  | "Fleet", "readiness" => Apply.run Fleet.readiness
  | "Fleet", "transition" => Apply.run Fleet.transition
  | "Fleet", "outputTest" => Apply.run Fleet.outputTest
  | "Fleet", "agentChange" => Apply.run Fleet.agentChange
  | "Fleet", "guidance" => Apply.run Fleet.guidance
  | "Fleet", "roads" => Apply.run Fleet.roads
  | "Apron", "grantVerdict" => Apply.run Apron.grantVerdict
  | "Apron", "escortView" => Apply.run Apron.escortView
  | "Apron", "proposal" => Apply.run Apron.proposal
  | "Apron", "updateCell" => Apply.run Apron.updateCell
  | "Apron", "updateStatus" => Apply.run Apron.updateStatus
  | "VehicleStop", "observe" => Apply.run VehicleStop.Words.observe
  | "Emergency", "responder" => Apply.run Emergency.responder
  | "Emergency", "familiarity" => Apply.run Emergency.familiarity
  | "Emergency", "responseSubjects" => Apply.run Emergency.responseSubjects
  | "Emergency", "medical" => Apply.run Emergency.medical
  | "Emergency", "medicalSubjects" => Apply.run Emergency.medicalSubjects
  | "Emergency", "record" => Apply.run Emergency.record
  | "Emergency", "staff" => Apply.run Emergency.staff
  | "Emergency", "alarm" => Apply.run Emergency.alarm
  | "Emergency", "emergencyPlan" => Apply.run Emergency.emergencyPlan
  | "Emergency", "incidentPlans" => Apply.run Emergency.incidentPlans
  | "Emergency", "contingencies" => Apply.run Emergency.contingencies
  | "Emergency", "support" => Apply.run Emergency.support
  | "Emergency", "coordination" => Apply.run Emergency.coordination
  | "Emergency", "notification" => Apply.run Emergency.notification
  | "Emergency", "significant" => Apply.run Emergency.significant
  | "Emergency", "waterRescue" => Apply.run Emergency.waterRescue
  | "Emergency", "capacity" => Apply.run Emergency.capacity
  | "Emergency", "participants" => Apply.run Emergency.participants
  | "Emergency", "reviewCycle" => Apply.run Emergency.reviewCycle
  | "Emergency", "exercise" => Apply.run Emergency.exercise
  | "Fuel", "program" => Apply.run Fuel.program
  | "Fuel", "interval" => Apply.run Fuel.interval
  | "Fuel", "record" => Apply.run Fuel.record
  | "Fuel", "supervisor" => Apply.run Fuel.supervisor
  | "Fuel", "incident" => Apply.run Fuel.incident
  | "Safeguards", "obstruction" => Apply.run Safeguards.obstruction
  | "Safeguards", "aidConstruction" => Apply.run Safeguards.aidConstruction
  | "Safeguards", "aidSecurity" => Apply.run Safeguards.aidSecurity
  | "Safeguards", "signals" => Apply.run Safeguards.signals
  | "Safeguards", "publicEntry" => Apply.run Safeguards.publicEntry
  | "Safeguards", "blast" => Apply.run Safeguards.blast
  | "Safeguards", "workArea" => Apply.run Safeguards.workArea
  | "Safeguards", "workAccess" => Apply.run Safeguards.workAccess
  | "Safeguards", "aidArea" => Apply.run Safeguards.aidArea
  | "Safeguards", "marking" => Apply.run Safeguards.marking
  | "Safeguards", "lighting" => Apply.run Safeguards.lighting
  | "Safeguards", "utilities" => Apply.run Safeguards.utilities
  | "Safeguards", "restriction" => Apply.run Safeguards.restriction
  | "Inspection", "update" => Apply.run Inspection.update
  | "Inspection", "assess" => Apply.run Inspection.assess
  | "Inspection", "combine" => Apply.run Inspection.combine
  | "Tower", "slot" => Apply.run Tower.slot
  | "Tower", "period" => Apply.run Tower.period
  | "Tower", "account" => Apply.run Tower.account
  | "Tower", "survey" => Apply.run Tower.survey
  | "Tower", "reply" => Apply.run Tower.reply
  | "Wildlife", "occurrence" => Apply.run Wildlife.occurrence
  | "Wildlife", "plan" => Apply.run Wildlife.plan
  | "Wildlife", "periodic" => Apply.run Wildlife.periodic
  | "Wildlife", "event" => Apply.run Wildlife.event
  | "Wildlife", "combine" => Apply.run Wildlife.combine
  | "Rescue", "capability" => Apply.run Rescue.Words.capability
  | "Rescue", "loss" => Apply.run Rescue.Words.loss
  | "Rescue", "drill" => Apply.run Rescue.Words.drill
  | "Rescue", "tally" => Apply.run Rescue.Words.tally
  | "Rescue", "verdict" => Apply.run Rescue.Words.verdict
  | "Outage", "outage" => Apply.run Outage.Words.outage
  | "Outage", "permit" => Apply.run Outage.Words.permit
  | "Terminal", "visual" => Apply.run Terminal.visual
  | "Terminal", "tower" => Apply.run Terminal.tower
  | "Terminal", "pilot" => Apply.run Terminal.pilot
  | "Terminal", "wake" => Apply.run Terminal.wake
  | "Terminal", "advisory" => Apply.run Terminal.advisory
  | "Terminal", "multiple" => Apply.run Terminal.multiple
  | "Terminal", "overtake" => Apply.run Terminal.overtake
  | "Terminal", "radar" => Apply.run Terminal.radar
  | "Terminal", "exchange" => Apply.run Terminal.exchange
  | "Terminal", "joint" => Apply.run Terminal.joint
  | "Relief", "update" => Apply.run Relief.update
  | "Relief", "track" => Apply.run Relief.track
  | "Relief", "assess" => Apply.run Relief.assess
  | "Relief", "questionStanding" => Apply.run Relief.questionStanding
  | "Relief", "questionProgress" => Apply.run Relief.questionProgress
  | "Relief", "combine" => Apply.run Relief.combine
  | "Relief", "answerAssumption" => Apply.run Relief.answerAssumption
  | "Relief", "answerRelief" => Apply.run Relief.answerRelief
  | "Relief", "attempt" => Apply.run Relief.attempt
  | "Marking", "observe" => Apply.run Marking.observe
  | "Marking", "conclude" => Apply.run Marking.conclude
  | "Habitat", "force" => Apply.run Habitat.force
  | "Habitat", "forceAt" => Apply.run Habitat.forceAt
  | "Habitat", "seek" => Apply.run Habitat.seek
  | "Habitat", "planLink" => Apply.run Habitat.planLink
  | "Habitat", "claimPlan" => Apply.run Habitat.claimPlan
  | "Habitat", "eventLink" => Apply.run Habitat.eventLink
  | "Habitat", "claimEvent" => Apply.run Habitat.claimEvent
  | "Habitat", "chainLink" => Apply.run Habitat.chainLink
  | "Habitat", "claimChain" => Apply.run Habitat.claimChain
  | "Habitat", "unite" => Apply.run Habitat.unite
  | "RadarWake", "cell" => Apply.run RadarWake.cell
  | "RadarWake", "distance" => Apply.run RadarWake.distance
  | "RadarWake", "nowgt" => Apply.run RadarWake.nowgt
  | "RadarWake", "approach" => Apply.run RadarWake.approach
  | "RadarWake", "substitute" => Apply.run RadarWake.substitute
  | "RadarWake", "parallelIE" => Apply.run RadarWake.parallelIE
  | "RadarWake", "matchNotice" => Apply.run RadarWake.matchNotice
  | "RadarWake", "notice" => Apply.run RadarWake.notice
  | "ArrivalDuty", "trigger" => Apply.run ArrivalDuty.Words.trigger
  | "ArrivalDuty", "advisory" => Apply.run ArrivalDuty.Words.advisory
  | "ArrivalDuty", "separation" => Apply.run ArrivalDuty.Words.separation
  | "ArrivalDuty", "visual" => Apply.run ArrivalDuty.Words.visual
  | "ArrivalDuty", "wind" => Apply.run ArrivalDuty.Words.wind
  | "ArrivalDuty", "assist" => Apply.run ArrivalDuty.Words.assist
  | "SpecialDuty", "duty" => Apply.run SpecialDuty.duty
  | "SpecialDuty", "prefer" => Apply.run SpecialDuty.prefer
  | "SpecialDuty", "follow" => Apply.run SpecialDuty.follow
  | "SpecialDuty", "finding" => Apply.run SpecialDuty.finding
  | "RunwayUse", "combination" => Apply.run RunwayUse.combination
  | "RunwayUse", "supervision" => Apply.run RunwayUse.supervision
  | "RunwayUse", "simultaneous" => Apply.run RunwayUse.simultaneous
  | "RunwayUse", "basis" => Apply.run RunwayUse.basis
  | "RunwayUse", "landing" => Apply.run RunwayUse.landing
  | "RunwayUse", "directiveItem" => Apply.run RunwayUse.directiveItem
  | "RunwayUse", "osReview" => Apply.run RunwayUse.osReview
  | "RunwayUse", "nightIntersection" => Apply.run RunwayUse.nightIntersection
  | "RunwayUse", "dailyEntry" => Apply.run RunwayUse.dailyEntry
  | "RunwayUse", "submission" => Apply.run RunwayUse.submission
  | "RunwayUse", "changeNotice" => Apply.run RunwayUse.changeNotice
  | "RunwayUse", "approval" => Apply.run RunwayUse.approval
  | "RunwayUse", "annualReview" => Apply.run RunwayUse.annualReview
  | "RunwayUse", "runwayDirective" => Apply.run RunwayUse.runwayDirective
  | "RunwayUse", "authorization" => Apply.run RunwayUse.authorization
  | "RunwayUse", "memoryAid" => Apply.run RunwayUse.memoryAid
  | "RunwayUse", "exception" => Apply.run RunwayUse.exception
  | "RunwayUse", "coordinator" => Apply.run RunwayUse.coordinator
  | "RunwayUse", "performance" => Apply.run RunwayUse.performance
  | "RunwayUse", "diagrams" => Apply.run RunwayUse.diagrams
  | "RunwayUse", "exitDirective" => Apply.run RunwayUse.exitDirective
  | "TakeoffWeather", "scope" => Apply.run TakeoffWeather.Words.scope
  | "TakeoffWeather", "minima" => Apply.run TakeoffWeather.Words.minima
  | "TakeoffWeather", "departure" => Apply.run TakeoffWeather.Words.departure
  | "TakeoffWeather", "obstacle" => Apply.run TakeoffWeather.Words.obstacle
  | "TakeoffWeather", "conversion" => Apply.run TakeoffWeather.Words.conversion
  | "TakeoffWeather", "rvrRow" => Apply.run TakeoffWeather.Words.rvrRow
  | "TakeoffWeather", "visibility" => Apply.run TakeoffWeather.Words.visibility
  | "TakeoffWeather", "weather121" => Apply.run TakeoffWeather.Words.weather121
  | "TakeoffWeather", "weather125" => Apply.run TakeoffWeather.Words.weather125
  | "TakeoffWeather", "source" => Apply.run TakeoffWeather.Words.source
  | "TakeoffWeather", "straightIn" => Apply.run TakeoffWeather.Words.straightIn
  | "TakeoffWeather", "takeoff135" => Apply.run TakeoffWeather.Words.takeoff135
  | "RightOfWay", "vigilance" => Apply.run RightOfWay.vigilance
  | "RightOfWay", "giveWay" => Apply.run RightOfWay.giveWay
  | "RightOfWay", "distress" => Apply.run RightOfWay.distress
  | "RightOfWay", "rightHand" => Apply.run RightOfWay.rightHand
  | "RightOfWay", "categories" => Apply.run RightOfWay.categories
  | "RightOfWay", "headOn" => Apply.run RightOfWay.headOn
  | "RightOfWay", "overtaken" => Apply.run RightOfWay.overtaken
  | "RightOfWay", "overtaking" => Apply.run RightOfWay.overtaking
  | "RightOfWay", "landing" => Apply.run RightOfWay.landing
  | "RightOfWay", "forcing" => Apply.run RightOfWay.forcing
  | "RightOfWay", "lower" => Apply.run RightOfWay.lower
  | "RightOfWay", "cutIn" => Apply.run RightOfWay.cutIn
  | "RightOfWay", "waterVessels" => Apply.run RightOfWay.waterVessels
  | "RightOfWay", "waterGiveWay" => Apply.run RightOfWay.waterGiveWay
  | "RightOfWay", "crossing" => Apply.run RightOfWay.crossing
  | "RightOfWay", "waterHeadOn" => Apply.run RightOfWay.waterHeadOn
  | "RightOfWay", "waterOvertaken" => Apply.run RightOfWay.waterOvertaken
  | "RightOfWay", "waterOvertaking" => Apply.run RightOfWay.waterOvertaking
  | "RightOfWay", "care" => Apply.run RightOfWay.care
  | "RightOfWay", "night" => Apply.run RightOfWay.night
  | "RightOfWay", "positionLights" => Apply.run RightOfWay.positionLights
  | "RightOfWay", "parking" => Apply.run RightOfWay.parking
  | "RightOfWay", "anchoring" => Apply.run RightOfWay.anchoring
  | "RightOfWay", "anticollision" => Apply.run RightOfWay.anticollision
  | "RightOfWay", "groundCritical" => Apply.run RightOfWay.groundCritical
  | "FacilityPlan", "nonvisibility" => Apply.run FacilityPlan.nonvisibility
  | "FacilityPlan", "selection" => Apply.run FacilityPlan.selection
  | "FacilityPlan", "factor" => Apply.run FacilityPlan.factor
  | "FacilityPlan", "authority" => Apply.run FacilityPlan.authority
  | "FacilityPlan", "opening" => Apply.run FacilityPlan.opening
  | "FacilityPlan", "suggestion" => Apply.run FacilityPlan.suggestion
  | "FacilityPlan", "report" => Apply.run FacilityPlan.report
  | "FacilityPlan", "waiver" => Apply.run FacilityPlan.waiver
  | "FacilityPlan", "reversion" => Apply.run FacilityPlan.reversion
  | "FacilityPlan", "smgcs" => Apply.run FacilityPlan.smgcs
  | "FacilityPlan", "pofz" => Apply.run FacilityPlan.pofz
  | "FacilityPlan", "deicePlan" => Apply.run FacilityPlan.deicePlan
  | "FacilityPlan", "deiceContent" => Apply.run FacilityPlan.deiceContent
  | "FacilityPlan", "deiceTraining" => Apply.run FacilityPlan.deiceTraining
  | "FacilityPlan", "deiceEvent" => Apply.run FacilityPlan.deiceEvent
  | "FacilityPlan", "deiceRelease" => Apply.run FacilityPlan.deiceRelease
  | "FacilityPlan", "deiceCapacity" => Apply.run FacilityPlan.deiceCapacity
  | "FacilityPlan", "deiceAdvice" => Apply.run FacilityPlan.deiceAdvice
  | "Reopening", "step" => Apply.run Reopening.step
  | _, _ => fun _ => none

private def parseWords (s : String) : IO (List UInt64) :=
  (s.splitOn " ").mapM fun arg => do
    let some n := arg.toNat? | throw <| IO.userError s!"Invalid word {arg}"
    unless n < 2^64 do throw <| IO.userError s!"Word out of range {arg}"
    return n.toUInt64

def compareLine (line : String) : IO Unit := do
  let [program, name, inputs, outputs] := line.splitOn "|"
    | throw <| IO.userError s!"Invalid case line {line}"
  let args ← parseWords inputs
  let some result := dispatch program name args
    | throw <| IO.userError s!"Unknown program, export or arity in {line}"
  verifyWords ("atc" ++ program) name args (← parseWords outputs) result

end TestSupport.ATC

def main : IO Unit := do
  let source ← IO.getStdin
  repeat
    let line ← source.getLine
    if line.isEmpty then break
    TestSupport.ATC.compareLine line.trimAscii.toString
