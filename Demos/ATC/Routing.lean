module

public import Demos.ATC.Model

@[expose] public section

/-! Static validation of a proposed taxi route against a supplied labelled airport graph.  The
graph and the airport's table of active assignments are trusted inputs.  The validator accepts a
route only when the graph belongs to the airport, every step follows a segment of the graph in its
direction with the label that the step names, and the steps reach the named end, which must be a
vertex of the graph even for a route with no steps.  A taxi step must follow a segment labelled
plain.  A crossing step must follow a segment labelled with the point of the step's assignment,
leave a vertex marked as a holding position for that point's runway, and name an assignment of the
airport's table at a point of the airport.  The result lists the crossings in order, each of which
the separate authority over its physical runway must still grant.  Acceptance grants no crossing
and locates no aircraft. -/

namespace Demos.ATC.Routing

/-- The two directions of one physical runway.  The designator of `low` has the smaller heading,
such as 4L of the runway 4L/22R. -/
inductive Heading where
  | low | high
  deriving DecidableEq, Repr

def Heading.reverse : Heading → Heading
  | .low => .high
  | .high => .low

/-- A runway designator: one direction of the physical runway `runway`. -/
structure Designator where
  runway : Runway
  heading : Heading
  deriving DecidableEq, Repr

/-- The designator of the opposite direction, such as 22R for 4L. -/
def Designator.reciprocal (d : Designator) : Designator := ⟨d.runway, d.heading.reverse⟩

theorem Designator.reciprocal_runway (d : Designator) : d.reciprocal.runway = d.runway := rfl

theorem Designator.reciprocal_reciprocal (d : Designator) : d.reciprocal.reciprocal = d := by
  cases d with | mk r h => cases h <;> rfl

theorem Designator.reciprocal_ne (d : Designator) : d.reciprocal ≠ d := by
  cases d with | mk r h => cases h <;> nofun

/-- A vertex key, local to one airport's graph.  `Graph.HasVertex` gives the vertices of a
graph. -/
structure Vertex where
  key : Nat
  deriving DecidableEq, Repr

/-- A directed taxi segment.  With `crosses = none` the segment enters no runway.  With
`crosses = some p` it crosses the runway `p.runway` at `p`, from one side to the other, and enters
no other runway. -/
structure Segment where
  source : Vertex
  target : Vertex
  crosses : Option Point
  deriving DecidableEq, Repr

/-- The labelled graph of the airport named `airport`.  Its vertices are the endpoints of its
segments.  A segment is identified by its endpoints and its `crosses` label, so the data identify a
plain segment and a crossing segment with the same endpoints as distinct edges, and a proposed step
names the one it follows.  When the graph has both, a taxi step along the plain edge is accepted,
a crossing step along the other is accepted when it passes the checks of a crossing, and only the
crossing step yields a requirement.  The validator cannot tell which edge the aircraft will
take, so selecting the correct physical edge requires trusted input beyond the graph.  A pair
`(v, r)` of `holds` marks `v` as a holding position for the physical runway `r`.  An accepted route
describes the airport only when these lists do: the segments, with their directions and labels, are
the airport's taxi segments; a segment that would enter two runways is split at a vertex between
them; and a vertex marked for `r` lies at a holding position marking for `r` on the side from which
its segments cross `r`. -/
structure Graph where
  airport : Id .airport
  segments : List Segment
  holds : List (Vertex × Runway)
  deriving Repr

/-- `v` is a vertex of the graph: the source or the target of one of its segments. -/
def Graph.HasVertex (g : Graph) (v : Vertex) : Prop :=
  ∃ s ∈ g.segments, s.source = v ∨ s.target = v

instance (g : Graph) (v : Vertex) : Decidable (g.HasVertex v) := by
  unfold Graph.HasVertex
  infer_instance

/-- A proposed runway crossing: the heading of the designator that names the runway and the
controller assignment at the point.  The designator takes its runway from the assignment's point,
so the two cannot name different strips. -/
structure RunwayCrossing where
  heading : Heading
  assignment : Assignment
  deriving DecidableEq, Repr

def RunwayCrossing.point (c : RunwayCrossing) : Point := c.assignment.point

def RunwayCrossing.designator (c : RunwayCrossing) : Designator := ⟨c.point.runway, c.heading⟩

/-- One step of a proposed route, to the vertex `target`. -/
inductive Step where
  | taxi (target : Vertex)
  | cross (target : Vertex) (crossing : RunwayCrossing)
  deriving DecidableEq, Repr

def Step.crossing : Step → Option RunwayCrossing
  | .taxi _ => none
  | .cross _ c => some c

/-- A crossing from the vertex `hold` of the graph that the route was checked against, which the
runway's authority must grant. -/
structure Requirement where
  hold : Vertex
  crossing : RunwayCrossing
  deriving DecidableEq, Repr

/-- `Route a g v steps w reqs`: the steps lead from the vertex `v` of `g` to `w`, each along a
segment of `g` in its direction.  With no steps, `w` is `v`.  A taxi step follows a segment labelled
plain.  A crossing step follows the segment labelled with its point, leaves a vertex marked for the
point's runway, and names an assignment of the table of `a` at a point of `a`.  `reqs` has one
requirement for each crossing step, in the order of the steps, whose hold is the vertex that the
step leaves. -/
inductive Route (a : Airport) (g : Graph) :
    Vertex → List Step → Vertex → List Requirement → Prop
  | arrive {v : Vertex} : g.HasVertex v → Route a g v [] v []
  | taxi {v w t : Vertex} {rest : List Step} {reqs : List Requirement} :
    ⟨v, w, none⟩ ∈ g.segments → Route a g w rest t reqs →
    Route a g v (.taxi w :: rest) t reqs
  | cross {v w t : Vertex} {c : RunwayCrossing} {rest : List Step} {reqs : List Requirement} :
    ⟨v, w, some c.point⟩ ∈ g.segments → (v, c.point.runway) ∈ g.holds →
    c.assignment ∈ a.active → c.point.runway.airport = a.name →
    Route a g w rest t reqs → Route a g v (.cross w c :: rest) t (⟨v, c⟩ :: reqs)

/-- The checks of `validate` without the check of the graph's airport. -/
def follow (a : Airport) (g : Graph) : Vertex → List Step → Vertex → Option (List Requirement)
  | v, [], t => if v = t ∧ g.HasVertex v then some [] else none
  | v, .taxi w :: rest, t =>
    if ⟨v, w, none⟩ ∈ g.segments then follow a g w rest t else none
  | v, .cross w c :: rest, t =>
    if ⟨v, w, some c.point⟩ ∈ g.segments ∧ (v, c.point.runway) ∈ g.holds ∧
        c.assignment ∈ a.active ∧ c.point.runway.airport = a.name then
      (follow a g w rest t).map (⟨v, c⟩ :: ·)
    else none

/-- The requirements of the steps from `s` to `t`, or `none` when the graph belongs to another
airport, a step fails a check, the steps end elsewhere than `t`, or `t` is no vertex of the
graph. -/
def validate (a : Airport) (g : Graph) (s : Vertex) (steps : List Step) (t : Vertex) :
    Option (List Requirement) :=
  if g.airport = a.name then follow a g s steps t else none

variable {a : Airport} {g : Graph}

theorem route_of_follow {v t : Vertex} {steps : List Step} {reqs : List Requirement}
    (h : follow a g v steps t = some reqs) : Route a g v steps t reqs := by
  induction steps generalizing v reqs with
  | nil =>
    simp only [follow] at h
    split at h
    next hv =>
      obtain ⟨rfl, hk⟩ := hv
      cases h
      exact .arrive hk
    next => cases h
  | cons s rest ih =>
    cases s with
    | taxi w =>
      simp only [follow] at h
      split at h
      next hs => exact .taxi hs (ih h)
      next => cases h
    | cross w c =>
      simp only [follow] at h
      split at h
      next hc =>
        obtain ⟨hs, hh, ha, hn⟩ := hc
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .cross hs hh ha hn (ih hr)
      next => cases h

theorem follow_iff {v t : Vertex} {steps : List Step} {reqs : List Requirement} :
    follow a g v steps t = some reqs ↔ Route a g v steps t reqs := by
  refine ⟨route_of_follow, fun h => ?_⟩
  induction h with
  | arrive hv => rw [follow, ite_eq_left ⟨rfl, hv⟩]
  | taxi hs _ ih => rw [follow, ite_eq_left hs, ih]
  | cross hs hh ha hn _ ih => rw [follow, ite_eq_left ⟨hs, hh, ha, hn⟩, ih]; rfl

theorem validate_iff {s t : Vertex} {steps : List Step} {reqs : List Requirement} :
    validate a g s steps t = some reqs ↔ g.airport = a.name ∧ Route a g s steps t reqs := by
  by_cases h : g.airport = a.name <;> simp [validate, h, follow_iff]

theorem validate_eq_none {s t : Vertex} {steps : List Step} :
    validate a g s steps t = none ↔
      ∀ reqs, ¬ (g.airport = a.name ∧ Route a g s steps t reqs) := by
  refine ⟨fun h reqs hr => (nomatch h.symm.trans (validate_iff.mpr hr)), fun h => ?_⟩
  cases hv : validate a g s steps t with
  | none => rfl
  | some reqs => exact absurd (validate_iff.mp hv) (h reqs)

/-- A route starts and ends at vertices of the graph. -/
theorem route_vertices {u w : Vertex} {steps : List Step} {reqs : List Requirement}
    (h : Route a g u steps w reqs) : g.HasVertex u ∧ g.HasVertex w := by
  induction h with
  | arrive hv => exact ⟨hv, hv⟩
  | taxi hs _ ih => exact ⟨⟨_, hs, .inl rfl⟩, ih.2⟩
  | cross hs _ _ _ _ ih => exact ⟨⟨_, hs, .inl rfl⟩, ih.2⟩

/-- A route splits at the vertex where its first part ends, and its requirements split there in
order.  Read from right to left, routes compose. -/
theorem route_append_iff {u w : Vertex} {p q : List Step} {reqs : List Requirement} :
    Route a g u (p ++ q) w reqs ↔
      ∃ v r r', reqs = r ++ r' ∧ Route a g u p v r ∧ Route a g v q w r' := by
  induction p generalizing u reqs with
  | nil =>
    constructor
    · intro h
      exact ⟨u, [], reqs, rfl, .arrive (route_vertices h).1, h⟩
    · rintro ⟨v, r, r', rfl, ⟨⟩, h⟩
      exact h
  | cons s p ih =>
    constructor
    · intro h
      cases h with
      | taxi hs h =>
        obtain ⟨v, r, r', rfl, h₁, h₂⟩ := ih.mp h
        exact ⟨v, r, r', rfl, .taxi hs h₁, h₂⟩
      | cross hs hh ha hn h =>
        obtain ⟨v, r, r', rfl, h₁, h₂⟩ := ih.mp h
        exact ⟨v, _ :: r, r', rfl, .cross hs hh ha hn h₁, h₂⟩
    · rintro ⟨v, r, r', rfl, h₁, h₂⟩
      cases h₁ with
      | taxi hs h₁ => exact .taxi hs (ih.mpr ⟨v, _, r', rfl, h₁, h₂⟩)
      | cross hs hh ha hn h₁ => exact .cross hs hh ha hn (ih.mpr ⟨v, _, r', rfl, h₁, h₂⟩)

/-- The requirements name the crossings of the steps in order, with repeats, and nothing for a
taxi step. -/
theorem crossings_eq {v w : Vertex} {steps : List Step} {reqs : List Requirement}
    (h : Route a g v steps w reqs) :
    reqs.map Requirement.crossing = steps.filterMap Step.crossing := by
  induction h with
  | arrive => rfl
  | taxi _ _ ih => exact ih
  | cross _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

/-- A route with no steps ends where it starts, at a vertex of the graph, with no requirement, and
every vertex of the graph has one. -/
theorem route_nil_iff {v t : Vertex} {reqs : List Requirement} :
    Route a g v [] t reqs ↔ v = t ∧ g.HasVertex v ∧ reqs = [] := by
  constructor
  · intro h
    cases h with
    | arrive hv => exact ⟨rfl, hv, rfl⟩
  · rintro ⟨rfl, hv, rfl⟩
    exact .arrive hv

/-- A route with a taxi step after the steps `p` consists of a route of `p` to some vertex `v`, a
plain segment of the graph from `v` to the step's target, and a route of the remaining steps from
that target, and any three such parts form one.  The taxi step adds no requirement. -/
theorem taxi_step_iff {u w t : Vertex} {p q : List Step} {reqs : List Requirement} :
    Route a g u (p ++ .taxi w :: q) t reqs ↔
      ∃ v r r', reqs = r ++ r' ∧ Route a g u p v r ∧ ⟨v, w, none⟩ ∈ g.segments ∧
        Route a g w q t r' := by
  rw [route_append_iff]
  constructor
  · rintro ⟨v, r, r', rfl, h₁, h₂⟩
    cases h₂ with
    | taxi hs h₂ => exact ⟨v, r, r', rfl, h₁, hs, h₂⟩
  · rintro ⟨v, r, r', rfl, h₁, hs, h₂⟩
    exact ⟨v, r, r', rfl, h₁, .taxi hs h₂⟩

/-- The requirement `x` that follows the requirements `r` comes from a crossing step.  The steps
before it lead from the start to `x.hold` with exactly the requirements `r`.  The step's segment
leaves `x.hold` and crosses at the point of `x`, the hold is marked for the point's runway, and the
assignment is active at a point of the airport.  The steps after it lead from the segment's target
to the end with the requirements `r'`.  Conversely, such steps form a route with these
requirements. -/
theorem requirement_step_iff {u t : Vertex} {steps : List Step} {r r' : List Requirement}
    {x : Requirement} :
    Route a g u steps t (r ++ x :: r') ↔
      ∃ p w q, steps = p ++ .cross w x.crossing :: q ∧ Route a g u p x.hold r ∧
        ⟨x.hold, w, some x.crossing.point⟩ ∈ g.segments ∧
        (x.hold, x.crossing.point.runway) ∈ g.holds ∧ x.crossing.assignment ∈ a.active ∧
        x.crossing.point.runway.airport = a.name ∧ Route a g w q t r' := by
  constructor
  · intro h
    generalize hR : r ++ x :: r' = R at h
    induction h generalizing r with
    | arrive => cases r <;> cases hR
    | taxi hs _ ih =>
      obtain ⟨p, w, q, rfl, h₁, rest⟩ := ih hR
      exact ⟨.taxi _ :: p, w, q, rfl, .taxi hs h₁, rest⟩
    | cross hs hh ha hn h ih =>
      cases r with
      | nil =>
        cases hR
        exact ⟨[], _, _, rfl, .arrive ⟨_, hs, .inl rfl⟩, hs, hh, ha, hn, h⟩
      | cons y r =>
        injection hR with hy hR
        subst hy
        obtain ⟨p, w, q, rfl, h₁, rest⟩ := ih hR
        exact ⟨.cross _ _ :: p, w, q, rfl, .cross hs hh ha hn h₁, rest⟩
  · rintro ⟨p, w, q, rfl, h₁, hs, hh, ha, hn, h₂⟩
    exact route_append_iff.mpr ⟨x.hold, r, x :: r', rfl, h₁, .cross hs hh ha hn h₂⟩

/-- A crossing plan that carries a requirement's assignment meets the airport and table conjuncts
of `Plan.Valid`.  The route supplies no other conjunct, and no evidence for the crossing. -/
theorem plan_assignment {v w : Vertex} {steps : List Step} {reqs : List Requirement}
    {x : Requirement} {p : Plan} (h : Route a g v steps w reqs) (hx : x ∈ reqs)
    (hp : p.assignment = x.crossing.assignment) :
    p.crossing.point.runway.airport = a.name ∧ p.assignment ∈ a.active := by
  obtain ⟨r, r', rfl⟩ := List.append_of_mem hx
  obtain ⟨_, _, _, _, _, _, _, ha, hn, _⟩ := requirement_step_iff.mp h
  exact ⟨(congrArg (·.point.runway.airport) hp).trans hn, hp ▸ ha⟩

end Demos.ATC.Routing
