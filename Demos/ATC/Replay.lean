import Demos.ATC.Cases

/-! Run with lake env lean --run Demos/ATC/Replay.lean. -/

open Demos.ATC Demos.ATC.Cases

def actionName : Action → String
  | .cross .. => "Cross 4L at H"
  | .reportComplete => "Report completion"
  | .reserveDeparture _ => "Reserve next slot"

def describe (d : Decision) : String :=
  let verdict := match d.verdict with
    | .accept => "ACCEPT"
    | .reject => "REJECT"
    | .undetermined => "UNDETERMINED"
  let detail := match d with
    | .accept => ""
    | .missingPassage => " (passage of SWR17K at H unconfirmed, 3-7-2(g)(1) policy)"
    | .crossingOutstanding => " (crossing outstanding, completion report required by policy)"
    | other => s!" ({repr other})"
  verdict ++ detail

def main : IO Unit := do
  IO.println "Research simulation only. JFK-inspired crossing, DAL29 behind SWR17K."
  IO.println "The passage of SWR17K and subsequent events are hypothetical."
  let mut s := initial
  for i in scenario do
    let (nextState, answer) := step fixture plan s i
    s := nextState
    match i, answer with
    | .observe (.verbalCross _), _ => IO.println "  Record coordination for DAL29"
    | .observe (.passed d _), _ =>
      let name := if d = swiss then "SWR17K" else "DAL550"
      IO.println s!"  Record passage of {name} at H"
    | .observe (.clear _), _ => IO.println "  Record DAL29 clear"
    | .propose cmd, some d => IO.println s!"  {actionName cmd}    {describe d}"
    | _, _ => throw (IO.userError "Unexpected scenario event")
  IO.println "Synthetic wake example, A followed by B, roll start between 99 and 101 s."
  IO.println s!"  Current time in [280, 282] s    {repr (Wake.assess pair)}"
  IO.println s!"  Current time in [281, 282] s    {repr (Wake.assess {pair with now := ⟨281, 282⟩})}"
