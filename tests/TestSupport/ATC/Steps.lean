module

public import Demos.ATC.Cases

@[expose] public section

namespace TestSupport.ATC.Steps

open Demos.ATC Demos.ATC.Stream

def plan : Fields := ⟨1, 1, 1, 29, 1, 2, 1, 1, 17, 2⟩
def prior : Fields := { plan with departureAircraft := 550, operation := 1 }
def next : Fields := { plan with departureAircraft := 81, operation := 3 }

def scenario : List Message :=
  [⟨1, 0, plan⟩, ⟨3, 0, prior⟩, ⟨8, 0, plan⟩, ⟨3, 0, plan⟩, ⟨8, 0, plan⟩,
    ⟨10, 0, next⟩, ⟨7, 0, plan⟩, ⟨10, 0, next⟩, ⟨9, 0, plan⟩, ⟨10, 0, next⟩]

theorem scenario_eq : scenario.map Message.input = Cases.scenario := rfl

def emit (x : UInt64) (m : Message) : IO UInt64 := do
  let (s, d) := step Cases.fixture Cases.plan (unpack x) m.input
  let result := process 1 1 plan x m
  let expected := (pack s, Demos.ATC.Stream.reply d)
  unless result == expected do
    throw <| IO.userError s!"state {x} message {repr m}: expected {expected}, got {result}"
  let words := [1, 1] ++ plan.words ++ [x, m.op, m.condition] ++ m.fields.words
  let args := " ".intercalate (words.map fun w => s!"i64:{w}")
  IO.println s!"atcStep|transition|list:i64,i64|{args}|{expected.1} {expected.2}|0|0"
  return expected.1

def cases : IO Unit := do
  let mut s := 0
  for m in scenario do
    s ← emit s m
  for i in List.range 256 do
    for m in ([⟨8, 0, plan⟩, ⟨9, 0, plan⟩, ⟨10, 0, next⟩] : List Message) do
      discard <| emit i.toUInt64 m
  for m in ([⟨0, 0, plan⟩, ⟨2, 0, plan⟩, ⟨4, 0, plan⟩, ⟨5, 0, plan⟩, ⟨6, 0, plan⟩,
      ⟨3, 0, { plan with point := 2 }⟩, ⟨8, 0, { plan with issuer := 2 }⟩,
      ⟨8, 1, plan⟩, ⟨8, 2, plan⟩, ⟨10, 0, plan⟩, ⟨Cases.endOfClock, 0, plan⟩] :
      List Message) do
    discard <| emit 3 m
  discard <| emit 259 ⟨8, 0, plan⟩

end TestSupport.ATC.Steps
