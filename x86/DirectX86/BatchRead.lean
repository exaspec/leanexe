module

public import DirectX86.ReadAccess

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

variable {α : Type} {s : WpEnv} {m : Contents} {r : Regs} {p : Prog α} {t : Sem α}
    {P : α → Prop} {k n i : Nat} {plan : StringBatch}

namespace Batch

def words (f : Nat → α) (n : Nat) := (List.range' 0 n).map f

def extract (l : List (Option α)) := (l.takeWhile Option.isSome).filterMap id

def allows (a : α) (v : Option α) : Prop := ∀ y, v = some y → y = a

theorem collect {f : Nat → α} {xs : List (Option α)}
    (rel : Paired (fun v (P : Option α → Prop) => P v) xs
      ((List.range' k n).map (fun i => allows (f i)))) :
    ∃ p, p ≤ n ∧ extract xs = (List.range' k p).map f := by
  induction n generalizing k xs with
  | zero =>
    simp only [List.range'_zero, List.map_nil] at rel
    cases rel
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    rw [List.range'_succ,List.map_cons] at rel
    cases rel with
    | @cons a _ tail _ ha later =>
      cases a with
      | none => exact ⟨0,Nat.zero_le _,rfl⟩
      | some v =>
        obtain ⟨p,le,eq⟩ := ih later
        obtain rfl := ha v rfl
        refine ⟨p+1,Nat.succ_le_succ le,?_⟩
        rw [List.range'_succ,List.map_cons,← eq]
        rfl

def laterTrees (s : WpEnv) (r : Regs) (elem : Nat → Sem α) (ks : List Nat) :=
  ks.map fun i => detached s r (elem i)

theorem later {f : Nat → α} {elem : Nat → Sem α} {ks : List Nat}
    (holds : ∀ i ∈ ks, Observes s m r (· = f i) (elem i)) :
    Paired (fun t A => Reads s m A false t)
      ((laterTrees s r elem ks).map Prog.toOption) (ks.map fun i => allows (f i)) := by
  induction ks with
  | nil => exact .nil
  | cons j ks ih =>
    exact .cons (holds j (.head _)).detach.option (ih fun i hi => holds i (.tail _ hi))

theorem detach (elem : Nat → Sem α) (ks : List Nat) :
    Sem.mapM (fun i => Sem.detach (elem i)) ks s.env r = .ret (laterTrees s r elem ks,r) := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    rw [Sem.mapM]
    exact bind_done rfl (bind_done ih rfl)

def Collected (plan : StringBatch) (f : Nat → α) (xs : List α) :=
  ∃ n, 0 < n ∧ n ≤ plan.ahead + 1 ∧ xs = words f n

theorem inOrder {ts : List (Prog α)} {ps : List (α → Prop)}
    (rel : Paired (fun t A => Reads s m A false t) ts ps) :
    Observes s m r (fun xs => Paired (fun a (A : α → Prop) => A a) xs ps)
      (Sem.mapM Sem.lift ts) := by
  induction rel with
  | nil => rw [Sem.mapM]; exact .pure .nil
  | cons run _ ih =>
    rw [Sem.mapM]
    exact (Observes.lift run).seq fun _ h => ih.seq fun _ l => .pure (.cons h l)

theorem read {f : Nat → α} {elem : Nat → Sem α}
    (holds : ∀ i, i ≤ plan.ahead → Observes s m r (· = f i) (elem i)) :
    Observes s m r (Collected plan f) (StringInstr.batch plan elem) := by
  rw [StringInstr.batch]
  refine Observes.bind (v := detached s r (elem 0)) (.done rfl rfl) ?_
  refine Observes.bind (.done (detach _ _) rfl) ?_
  have later := later (s := s) (m := m) (r := r) (f := f) (elem := elem)
    (ks := List.range' 1 plan.ahead) (by
      intro i hi
      apply holds
      rw [List.mem_range'] at hi
      omega)
  let ps := (· = some (f 0)) :: (List.range' 1 plan.ahead).map (fun i => allows (f i))
  let ts := ((detached s r (elem 0)).bind fun a => Prog.ret (some a)) ::
    (laterTrees s r elem (List.range' 1 plan.ahead)).map Prog.toOption
  have trees : Paired (fun t A => Reads s m A false t) ts ps :=
    .cons ((holds 0 (Nat.zero_le _)).detach.bind (.done rfl)) later
  have finish : ∀ xs, Paired (fun v (P : Option α → Prop) => P v) xs ps →
      Collected plan f (extract xs) := by
    intro xs rel
    unfold ps at rel
    cases rel with
    | cons h later =>
      obtain rfl := h
      obtain ⟨p,le,eq⟩ := collect later
      refine ⟨p+1,Nat.succ_pos _,Nat.succ_le_succ le,?_⟩
      rw [words,List.range'_succ,List.map_cons]
      exact congrArg (f 0 :: ·) eq
  split
  · exact (inOrder trees).seq fun xs checked => .pure (finish xs checked)
  · exact (Observes.lift (Reads.all trees)).seq fun xs checked => .pure (finish xs checked)

end Batch

#print axioms Batch.read

end LeanExe.X86.Memory
