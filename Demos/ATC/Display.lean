module

public import Demos.ATC.DisplaySpec

@[expose] public section

namespace Demos.ATC.Display

def overlap (conflict mode ceiling visibility : UInt64) : UInt64 :=
  if conflict ≤ 1 ∧ mode ≤ 2 then
    if conflict = 0 ∨ (0 < mode ∧ 800 ≤ ceiling ∧ 2000 ≤ visibility ∧
      (mode = 1 ∨ (1000 ≤ ceiling ∧ 3000 ≤ visibility))) then 1 else 2
  else 0

def indicator (outage cooperative enabled : UInt64) : UInt64 :=
  if outage ≤ 1 ∧ cooperative ≤ 1 ∧ enabled ≤ 1 then
    if enabled = 1 ∨ (outage = 0 ∧ cooperative = 0) then 1 else 2
  else 0

def purpose (certified use reviewed authorized : UInt64) : UInt64 :=
  if certified ≤ 1 ∧ use ≤ 5 ∧ reviewed ≤ 1 ∧ authorized ≤ 1 then
    if use = 0 ∨ (certified = 1 ∧ (use ≠ 5 ∨ (authorized = 1 ∧ reviewed = 1))) then 1 else 2
  else 0

def brief (during promptly : UInt64) : UInt64 :=
  if during ≤ 1 ∧ promptly ≤ 1 then
    if promptly = 1 ∨ during = 1 then 1 else 2
  else 0

def augment (used : UInt64) : UInt64 :=
  if used ≤ 1 then
    if used = 1 then 1 else 2
  else 0

def continuous (running : UInt64) : UInt64 :=
  if running ≤ 1 then
    if running = 1 then 1 else 2
  else 0

def identify (reported visual identified : UInt64) : UInt64 :=
  if reported ≤ 1 ∧ visual ≤ 1 ∧ identified ≤ 1 then
    if identified = 1 ∨ reported = 1 ∨ visual = 1 then 1 else 2
  else 0

def spurious (visible tower vehicle pilot : UInt64) : UInt64 :=
  if visible ≤ 1 ∧ tower ≤ 1 ∧ vehicle ≤ 1 ∧ pilot ≤ 1 then
    if (visible = 0 ∧ (pilot = 1 ∨ vehicle = 1)) ∨ (tower = 1 ∧ visible = 1) then 1 else 2
  else 0

def suppress (reported visual verified : UInt64) : UInt64 :=
  if reported ≤ 1 ∧ visual ≤ 1 ∧ verified ≤ 1 then
    if (visual = 1 ∨ reported = 1) ∧ verified = 1 then 1 else 2
  else 0

def recorded (dropped entry : UInt64) : UInt64 :=
  if dropped ≤ 1 ∧ entry ≤ 1 then
    if entry = 1 ∨ dropped = 0 then 1 else 2
  else 0

def heading (exact emergency agreed : UInt64) : UInt64 :=
  if exact ≤ 1 ∧ emergency ≤ 1 ∧ agreed ≤ 1 then
    if agreed = 1 ∨ emergency = 1 ∨ exact = 0 then 1 else 2
  else 0

def unidentified (unknownTarget : UInt64) : UInt64 :=
  if unknownTarget ≤ 1 then
    if unknownTarget = 0 then 1 else 2
  else 0

def assess (immediate visual display : UInt64) : UInt64 :=
  if immediate ≤ 1 ∧ visual ≤ 1 ∧ display ≤ 1 then
    if visual = 1 ∧ display = 1 ∧ immediate = 1 then 1 else 2
  else 0

def airborne (formation crossing acceptable goAround diversion : UInt64) : UInt64 :=
  if formation ≤ 1 ∧ crossing ≤ 1 ∧ acceptable ≤ 1 ∧ goAround ≤ 1 ∧ diversion ≤ 1 then
    if diversion = 1 ∨ goAround = 1 ∨ (acceptable = 1 ∧ crossing = 1 ∧ formation = 1) then 1 else 2
  else 0

def taxiway (goAround : UInt64) : UInt64 :=
  if goAround ≤ 1 then
    if goAround = 1 then 1 else 2
  else 0

def paired (goAround separated : UInt64) : UInt64 :=
  if goAround ≤ 1 ∧ separated ≤ 1 then
    if separated = 1 ∨ goAround = 1 then 1 else 2
  else 0

def response (issued judged : UInt64) : UInt64 :=
  if issued ≤ 1 ∧ judged ≤ 1 then
    if judged = 1 ∧ issued = 1 then 1 else 2
  else 0

end Demos.ATC.Display
