module

public import Demos.ATC.Emergency
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Emergency

verified_compile (exports := [responder, familiarity, responseSubjects, medical,
      medicalSubjects, record, staff, alarm, emergencyPlan, incidentPlans, contingencies,
      support, coordination, notification, significant, waterRescue, capacity, participants,
      reviewCycle, exercise]) compiled :=
  [responder, familiarity, responseSubjects, medical, medicalSubjects, record, staff, alarm,
      emergencyPlan, incidentPlans, contingencies, support, coordination, notification,
      significant, waterRescue, capacity, participants, reviewCycle, exercise]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Emergency.compiled.module

end Demos.ATC.Emergency
