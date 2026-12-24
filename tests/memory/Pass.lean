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

end PassTests
