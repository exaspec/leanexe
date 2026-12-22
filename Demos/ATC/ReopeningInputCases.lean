module

public import Demos.ATC.ReopeningInput

@[expose] public section

/-! This module holds kernel cases of the host's computed findings and of the reopening call on
them.  Each case decides `inputFindings` and `Demos.ATC.Reopening.step` with `decide`, and
`input_code` gives each code its meaning over the fitting records.  The opening is that of
airport 1 and runway 1 at version 7, and the reopening call has closure word 1 and current
version 6 unless a case says otherwise.  `⟨…⟩` gives the words of `Findings` in the order
authority, matching, selector, coordination, wind, procedures, and factors. -/

namespace Demos.ATC.Reopening.Input.Cases

/-- Every field known and positive: airport management issues the opening, the report names
the opening of airport 1 and runway 1 at version 7, the supervisor selects with no affected
facility and no competing wind considerations, the procedures comply, and every category is
considered. -/
def good : Observation where
  issuer := .known .management
  airport := .known .one
  runway := .known .one
  action := .known .one
  reported := 7
  selector := .known .supervisor
  delegation := .known false
  affected := .known false
  coordinated := .known false
  competing := .known false
  windFirst := .known false
  compliant := .known true
  safety := fun _ => .known .considered

/-- The code of the reopening call on the computed findings. -/
def code (c v : UInt64) (o : Observation) : UInt64 :=
  let f := inputFindings o 7
  (step c v 4 7 f.authority f.matching f.selector f.coordination f.wind f.procedures
    f.factors).code

/-- The successful case forwards.  It does not forward when the closure word is 0, when the
current version is 7, or when the current version is the top word. -/
theorem success :
    inputFindings good 7 = ⟨1, 1, 1, 1, 1, 1, 1⟩ ∧ code 1 6 good = 1 ∧ code 0 6 good = 2 ∧
      code 1 7 good = 2 ∧ code 1 18446744073709551615 good = 2 := by
  decide

/-- Missing facts that no finding needs keep every word 1: the delegation when the supervisor
selects, coordination when no facility is affected, and the wind preference when no wind
considerations compete.  A category known not applicable is met. -/
theorem irrelevant :
    let o : Observation := { good with
      delegation := .unknown
      coordinated := .unknown
      windFirst := .unknown
      safety := fun i => if i = 3 then .known .notApplicable else .known .considered }
    inputFindings o 7 = ⟨1, 1, 1, 1, 1, 1, 1⟩ ∧ code 1 6 o = 1 := by
  decide

/-- Mixed factor results: categories considered and not applicable with one category unknown
give the safety word 4, and the reopening is withheld.  A known omitted category with every
other category unknown gives 2. -/
theorem factors :
    let mixed : Observation := { good with
      safety := fun i =>
        if i = 0 then .known .considered else if i = 1 then .known .notApplicable
        else if i = 4 then .unknown else .known .considered }
    let omitted : Observation := { good with
      safety := fun i => if i = 2 then .known .omitted else .unknown }
    (inputFindings mixed 7).factors = 4 ∧ code 1 6 mixed = 2 ∧
      (inputFindings omitted 7).factors = 2 ∧ code 1 6 omitted = 2 ∧
      categoryWord omitted 0 = 4 ∧ categoryWord omitted 2 = 2 := by
  decide

/-- An unknown issuer admits the authorized tags 1 and 2 and the other four, so its word is 4.
Air traffic control as a known issuer fails (2), and the military operations office is met. -/
theorem issuer :
    (inputFindings { good with issuer := .unknown } 7).authority = 4 ∧
      code 1 6 { good with issuer := .unknown } = 2 ∧
      (inputFindings { good with issuer := .known .control } 7).authority = 2 ∧
      (inputFindings { good with issuer := .known .military } 7).authority = 1 ∧
      code 1 6 { good with issuer := .known .military } = 1 := by
  decide

/-- A report of version 6 for a proposal at version 7 fails the match, also with the reported
airport and runway unknown, and so does a known report of airport 2 or of a closing.  An unknown
reported runway gives 4. -/
theorem report :
    (inputFindings { good with reported := 6 } 7).matching = 2 ∧
      code 1 6 { good with reported := 6 } = 2 ∧
      (inputFindings { good with reported := 6, runway := .unknown, airport := .unknown } 7
        ).matching = 2 ∧
      (inputFindings { good with airport := .known .two } 7).matching = 2 ∧
      (inputFindings { good with action := .known .two } 7).matching = 2 ∧
      (inputFindings { good with runway := .unknown } 7).matching = 4 := by
  decide

/-- An unknown coordination with an affected facility gives 4, and so does an unknown
affected facility without coordination.  A known affected facility with coordination is met.
A delegated position without the directive fails the selector finding, and an unknown selector
gives 4. -/
theorem selection :
    (inputFindings { good with affected := .known true, coordinated := .unknown } 7).coordination
        = 4 ∧
      (inputFindings { good with affected := .unknown } 7).coordination = 4 ∧
      (inputFindings { good with affected := .known true, coordinated := .known true } 7
        ).coordination = 1 ∧
      (inputFindings { good with selector := .known .delegated } 7).selector = 2 ∧
      (inputFindings { good with selector := .unknown } 7).selector = 4 := by
  decide

/-- With every field unknown but the reported version, every word is 4, and the reopening is
withheld. -/
theorem unknown :
    let o : Observation := ⟨.unknown, .unknown, .unknown, .unknown, 7, .unknown, .unknown,
      .unknown, .unknown, .unknown, .unknown, .unknown, fun _ => .unknown⟩
    inputFindings o 7 = ⟨4, 4, 4, 4, 4, 4, 4⟩ ∧ code 1 6 o = 2 := by
  decide

#print axioms success
#print axioms irrelevant
#print axioms factors
#print axioms issuer
#print axioms report
#print axioms selection
#print axioms unknown
#print axioms Demos.ATC.Reopening.Input.represented_iff
#print axioms Demos.ATC.Reopening.Input.exists_fits
#print axioms Demos.ATC.Reopening.Input.group_sizes
#print axioms Demos.ATC.Reopening.Input.fused_group
#print axioms Demos.ATC.Reopening.Input.safety_fused
#print axioms Demos.ATC.Reopening.Input.input_fused
#print axioms Demos.ATC.Reopening.Input.input_code
#print axioms Demos.ATC.Reopening.Input.input_sound
#print axioms Demos.ATC.Reopening.Input.input_valid
#print axioms Demos.ATC.Reopening.Input.positive_iff
#print axioms Demos.ATC.Reopening.Input.input_code_typed
#print axioms Demos.ATC.Reopening.Input.factors_cover
#print axioms Demos.ATC.Reopening.Input.missing_category

end Demos.ATC.Reopening.Input.Cases
