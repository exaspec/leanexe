import LeanExe.Optimization.Pass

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

end PassTests
