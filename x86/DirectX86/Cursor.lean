module

public import DirectX86.ScanStep

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

def Pending (v : View) (m : Module) (d : Nat) (ls : List Target) (base : Nat)
    (s : Stack) (prog : Program) (a : Builder) (out : Option Stack) (b : Builder) : Prop :=
  ∃ r, Rules m v.frame d ls base r ∧ Seen v (r.run s prog) a out b

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {f : Frame} {m : Module} {fn : Function} {v : View}
variable {d base : Nat} {ls : List Target} {s t : Stack} {prog : Program}
    {out : Option Stack} {op : Instruction}
variable {r : Scan} {x : Build Stack} {y : Build Unit}

theorem Seen.pending (h : Seen v (sequence m v.frame (d+1) ls s prog) a out b) :
    Pending v m d ls s.length s prog a out b := by
  obtain ⟨r, eq, rules⟩ := scan m v.frame d ls s prog
  rw [eq] at h
  exact ⟨r, rules, h⟩

theorem Seen.depth (h : Seen v (sequence m v.frame d ls s prog) a out b) :
    ∃ k, d = k+1 ∧ Pending v m k ls s.length s prog a out b := by
  cases d with
  | zero => have := h.run; rw [sequence.eq_1] at this; contradiction
  | succ k => exact ⟨k, rfl, h.pending⟩

theorem Rules.stays (rules : Rules m f d ls base r) (s : Stack) (p : Program) :
    Stays body (r.run s p) :=
  Stays.bind (Stays.forList _ _ rules.grows) rules.stable

theorem Pending.nil (h : Pending v m d ls base s [] a out b) : out = some s ∧ b = a := by
  obtain ⟨r,rules,seen⟩ := h
  rw [Scan.run, List.forIn_nil, pure_bind, rules.next] at seen
  exact ⟨seen.pure.1.symm,seen.pure.2⟩

def Scan.follow (r : Scan) (prog : Program) (y : ForInStep Slot.State) : Build (Option Stack) :=
  (match y with
    | .done current => pure current
    | .yield current => forIn prog current r.step) >>= r.finish

theorem Rules.head (rules : Rules m v.frame d ls base r)
    (seen : Seen v (r.run s (op::prog)) a out b) :
    ∃ result mid, Seen v (r.step op (none,s)) a result mid ∧
      Seen v (r.follow prog result) mid out b := by
  rw [Scan.run, List.forIn_cons, bind_assoc] at seen
  obtain ⟨result,mid,head,tail⟩ := seen.split (rules.grows _ _) (by
    intro result
    cases result with
    | done x => exact Stays.bind (Stays.ret _) rules.stable
    | yield x => exact Stays.bind (Stays.forList _ _ rules.grows) rules.stable)
  refine ⟨result,mid,head,?_⟩
  cases result <;> exact tail

theorem Rules.nextPart (rules : Rules m v.frame d ls base r) {result : ForInStep Slot.State}
    (endStep : Seen v (pure (more t)) a result c) (rest : Seen v (r.follow prog result) c out b) :
    Pending v m d ls base t prog a out b := by
  obtain ⟨rfl,rfl⟩ := endStep.pure
  exact ⟨r,rules,rest⟩

theorem Rules.advance (rules : Rules m v.frame d ls base r)
    (h : Seen v (r.run s (op::prog)) a out b)
    (eq : r.step op (none,s) = (do return more (← x))) (ok : Stays body x) :
    ∃ t c, Seen v x a t c ∧ Pending v m d ls base t prog c out b := by
  simp only [Scan.run, List.forIn_cons, eq, bind_assoc, pure_bind, more] at h
  obtain ⟨t,c,head,tail⟩ := h.split ok (fun st => rules.stays st prog)
  exact ⟨t,c,head,r,rules,tail⟩

theorem Rules.halt (rules : Rules m v.frame d ls base r)
    (h : Seen v (r.run s (op::prog)) a out b)
    (eq : r.step op (none,s) = (do y; return stop s)) (ok : Stays body y) :
    Seen v y a () b ∧ out = none := by
  simp only [Scan.run, List.forIn_cons, eq, bind_assoc, pure_bind, stop, rules.done] at h
  obtain ⟨_,c,head,tail⟩ := h.split ok (fun _ => Stays.ret _)
  obtain ⟨rfl,rfl⟩ := tail.pure
  exact ⟨head,rfl⟩

theorem Pending.plain (h : Pending v m d ls base s (op::prog) a out b)
    (kind : Slot.straight op = true) :
    ∃ t c, Seen v (Native.plain m v.frame base s op) a t c ∧
      Pending v m d ls base t prog c out b := by
  obtain ⟨r,rules,seen⟩ := h
  exact rules.advance seen (rules.plain _ _ kind) (Stays.plain_t _ _ _ _ _)

theorem Pending.trap (h : Pending v m d ls base s (.unreachable::prog) a out b) :
    Seen v (fault v.frame 1) a () b ∧ out = none := by
  obtain ⟨r,rules,seen⟩ := h
  exact rules.halt seen (rules.unreachable _) (Stays.fault_t _ _)

theorem Pending.ret (h : Pending v m d ls base s (.ret::prog) a out b) :
    Seen v (branch v.frame base s ⟨v.frame.returned,0,v.frame.results.reverse⟩) a () b ∧
      out = none := by
  obtain ⟨r,rules,seen⟩ := h
  exact rules.halt seen (rules.ret _) (Stays.branch_t _ _ _ _)

theorem Seen.progress (h : Seen v (r.run s (op::prog)) a out b) :
    ∀ e : String, r.step op (none,s) ≠ throw e := by
  intro e eq
  have run := h.run
  rw [Scan.run, List.forIn_cons, eq, bind_assoc] at run
  contradiction

theorem Pending.br (h : Pending v m d ls base s (.br n::prog) a out b) :
    ∃ dst, ls[n]? = some dst ∧ Seen v (branch v.frame base s dst) a () b ∧ out = none := by
  obtain ⟨r,rules,seen⟩ := h
  rcases rules.br n s with ⟨dst,hit,eq⟩ | ⟨e,err⟩
  · exact ⟨dst,hit,rules.halt seen eq (Stays.branch_t _ _ _ _)⟩
  · exact False.elim (seen.progress e err)

#print axioms Seen.depth
#print axioms Pending.plain
#print axioms Pending.br

end LeanExe.X86.Native.Interval
