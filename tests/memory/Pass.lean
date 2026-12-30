import LeanExe.Optimization.File
import LeanExe.Optimization.Validate

open LeanExe.Optimization Wasm

namespace PassTests

def copy : Pass Eq where
  apply m := .ok ⟨m, rfl⟩

def stop (why : String) : Pass Eq where
  apply _ := .error why

def start : Module := { funcs := [] }

def failure {R : Contract} (p : Pass R) : Option String :=
  match p.run start with
  | .error msg => some msg
  | .ok _ => none

#guard ((copy.followedBy copy).run start).isOk
#guard failure ((stop "first").followedBy (stop "second")) == some "first"
#guard failure (copy.followedBy (stop "second")) == some "second"

theorem same {a b : Module}
    (h : (copy.compose copy Eq.trans).run a = .ok b) : a = b :=
  (copy.compose copy Eq.trans).sound h

#print axioms same
#print axioms LeanExe.Optimization.Pass.sound

-- Even a rewrite that returns the right function bodies must respect the
-- entire contract. Changing the memory declaration suffices for rejection.
def altered : Module := { start with memory := some { pagesMin := 1 } }

def validated (edit : Module → Except String Module) : Pass Eq :=
  validate start start (R := Eq) rfl edit

#guard ((validated pure).run start).isOk
#guard !((validated pure).run altered).isOk
#guard !((validated (fun _ => .ok altered)).run start).isOk
#guard failure (validated (fun _ => .error "no rule")) == some "no rule"
#guard !(sameModule { start with startFunc := some 10 } { start with startFunc := some 10 }).isOk

#print axioms LeanExe.Optimization.sameModule
#print axioms LeanExe.Optimization.validate
#print axioms LeanExe.Optimization.Pass.file_sound

-- Canonical bytes survive identity. A malformed file and an otherwise
-- harmless extra custom section must both be refused.
private def roundTrip : Bool := Id.run do
  let .ok bytes := Wasm.Encoding.encode start | return false
  let .ok out := copy.runFile bytes | return false
  let custom := bytes ++ ⟨#[0, 1, 0]⟩
  return bytes == out && !(copy.runFile custom).isOk && !(copy.runFile ⟨#[]⟩).isOk

#guard roundTrip

end PassTests
