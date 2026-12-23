module

public import DirectX86.MachineCycle
public import X86User.Proofs.Fair
public import X86.Proofs.Reachable

@[expose] public section

open X86 X86.User X86.User.Linux X86.Demo
namespace LeanExe.X86.Execution.SingleThread

set_option maxRecDepth 12000

abbrev Process := UserMachine interface State
abbrev TaskState := Thread interface State

def atThread (k : State) (t : TaskState) (mem : Memory Nat) : Process :=
  ⟨[t],k,mem,none⟩

def inUser : Threads interface State → Prop
  | [.ready _] | [.running _ false _] => True
  | _ => False

def quiet (X : Setting) : Lts Activity Process :=
  fun a l b => User.Step x86Isa X.config X.scope.linux a (l,none) b ∧
    b.kernel = a.kernel ∧ b.status = none ∧ inUser b.threads

def inside (k : State) (r : Regs) (m : Contents) (p : Prog Regs) :=
  atThread k (.running r false p) (.initial m)

variable {X : Setting} {k : State} {m : Contents} {r : Regs} {q : Req}
    {p : Prog Regs} {Q : Regs → InstrState → Prop} {F : Exception → InstrState → Prop}

def Clears (X : Setting) (buf : Memory Nat) (mem : Contents) :=
  buf = .initial mem ∨ Memory.Internal X.config.cfg.profile buf (.thread 0) (.initial mem)

variable {t : TaskState}

private theorem prefetched (a : Agent Nat) (buf : Table (Agent Nat) (List BufferEntry)) :
    (Memory.mk m buf (Table.const [])).setPrefetched a [] = ⟨m,buf,.const []⟩ := by
  have eq : (Table.const ([] : List Prefetched)).set a [] = .const [] := by
    apply Table.ext
    intro j
    simp [Table.get_set]
  exact congrArg (Memory.mk m buf) eq

private theorem drained (e : BufferEntry) :
    Clears X ((Memory.initial m).enqueue (.thread 0) e) (m.write e.bytes) := by
  have h := Memory.Internal.propagate (p := X.config.cfg.profile)
    (m := (Memory.initial m).enqueue (.thread 0) e) (i := .thread 0) [] e []
    (by simp [Memory.enqueue, Memory.setBuffer, Memory.initial, Table.get_set]) rfl
  have eq : ((Table.const ([] : List BufferEntry)).set (Agent.thread 0) [e]).set
      (.thread 0) [] = .const [] := by
    apply Table.ext
    intro j
    simp [Table.get_set]
  right
  simpa only [Memory.land, Memory.setBuffer, Memory.overwrite, Memory.enqueue, Memory.initial,
    Table.get_const, List.nil_append, List.append_nil, Agent.thread, Agent.isProcessor,
    ite_true, eq] using h

private theorem fetch (l : Loc) :
    UserAnswer X.config X.scope.linux (atThread k t (.initial m)) 0 r
      (.fetch l) (some (l.map m.get)) r (.initial m) := by
  apply UserAnswer.fetch
  have served := Memory.Serve.fetch (p := X.config.cfg.profile) (m := Memory.initial m)
    (i := Agent.thread 0) l
  have read : (Memory.initial m).fetched (Agent.thread 0) l = some (l.map m.get) := by
    simp [Memory.fetched, Memory.stale, Memory.initial, Memory.view, Memory.pending]
  rw [read] at served
  have after : (Memory.initial m).afterFetch (Agent.thread 0) []
      ((Memory.initial m).prefetched.get (Agent.thread 0)) = .initial m := prefetched _ _
  rw [after] at served
  exact served

private theorem updated (x : Contents) (a : Agent Nat) (n : Bool) (b : _root_.X86.Bytes) (l : Loc) :
    ((Memory.initial x).land n b).noteWrites a .plain l = .initial (x.write b) := by
  cases n <;> exact prefetched _ _

theorem answer {P : q.Ans → InstrState → Prop}
    (valid : Req.Modelled k.space r q)
    (ok : ReqWp X.config k.space X.footprint ⟨r,m,false⟩ q P) :
    ∃ a r' m' b, UserAnswer X.config X.scope.linux (atThread k t (.initial m)) 0 r q a r' b ∧
      Clears X b m' ∧ P a ⟨r',m',false⟩ := by
  cases q with
  | any =>
    exact ⟨_,_,_,_,.any (Nat.zero_le _),.inl rfl,ok _ (Nat.zero_le _)⟩
  | choice d =>
    have yes := Policy.admits_pick (X.config.cfg.profile d) false
    exact ⟨_,_,_,_,.choice yes,.inl rfl,ok _ yes⟩
  | translate => exact ⟨_,_,_,_,.translate,.inl rfl,ok.1⟩
  | fetch l => exact ⟨_,_,_,_,fetch l,.inl rfl,ok.2⟩
  | load l =>
    refine ⟨_,_,_,_,.exact (serves_load rfl rfl),.inl rfl,?_⟩
    rcases ok with ⟨_,known⟩|free
    · exact known m (fun _ _ => rfl)
    · exact free _
  | store kind bytes =>
    refine ⟨_,_,_,_,.store (.store ..),?_,ok.2⟩
    change Clears X (((Memory.initial m).enqueue (.thread 0) (.write kind bytes)).setPrefetched
      (.thread 0) []) (m.write bytes)
    rw [show ((Memory.initial m).enqueue (Agent.thread 0) (.write kind bytes)).setPrefetched
      (.thread 0) [] = _ from prefetched _ _]
    exact drained (.write kind bytes)
  | rmw who l f =>
    let old : l.Value := m.read _ l
    refine ⟨old,_,_,_,.update (.rmw _ _ ?_ ?_),.inl ?_,ok.2 m (fun _ _ => rfl)⟩
    · cases who <;> rfl
    · rw [Loc.oldBytes_change]
      exact (Contents.holds_place rfl).2 rfl
    · change ((Memory.initial m).land _ _).noteWrites (Agent.thread 0) .plain _ = _
      rw [updated, Loc.newBytes_change]
  | fence f =>
    cases f with
    | buffered b => exact ⟨_,_,_,_,.fence (.buffered _),drained (.fence b),ok⟩
    | lfence => exact ⟨_,_,_,_,.fence (.lfence rfl),.inl rfl,ok⟩
    | drain => exact ⟨_,_,_,_,.fence (.drain rfl),.inl rfl,ok⟩
    | discardPrefetch => exact ⟨_,_,_,_,.fence .discardPrefetch,.inl (prefetched _ _),ok⟩
    | discardRewritten => exact ⟨_,_,_,_,.fence .discardRewritten,.inl (prefetched _ _),ok⟩
  | persist => exact ⟨_,_,_,_,.persist,.inl rfl,ok⟩
  | changeTlb => exact ⟨_,_,_,_,.changeTlb,.inl rfl,ok ()⟩
  | platform op =>
    cases op with
    | readMsr i =>
      have hit : X.config.admitsMsr i ((X.config.fixedMsr i).map (·.value)) = true := by
        unfold UserConfig.admitsMsr
        cases X.config.fixedMsr i <;> simp
      exact ⟨_,_,_,_,.readMsr hit,.inl rfl,ok _ hit⟩
    | random | clock => contradiction
    | _ => contradiction
  | _ => contradiction

theorem thread {a b : TaskState} {m n : Memory Nat} {l : Activity}
    (current : switchTo 0 k = k)
    (one : UserStep x86Isa X.config X.scope.linux (atThread k a m) 0 a (l,none) b n) (active : inUser [b]) :
    quiet X (atThread k a m) l (atThread k b n) := by
  refine ⟨?_,rfl,rfl,active⟩
  apply User.Step.user (i := 0) (old := a) (new := b) (m := n) rfl
  rw [UserMachine.seenBy_eq (show X.scope.linux.viewOf 0 (atThread k a m).kernel =
    (atThread k a m).kernel from current)]
  exact one

theorem finish
    (delayed : ∀ e z, F e z → z.delayed = true)
    (wp : User.Wp X.config k.space X.footprint Q F p ⟨r,m,false⟩) :
    ∃ s u n, Q u ⟨s,n,false⟩ ∧ (switchTo 0 k = k →
      (quiet X).Reachable (inside k r m p) (inside k s n (.ret u))) := by
  induction p generalizing r m with
  | ret a => exact ⟨_,_,_,wp,fun _ => .start⟩
  | exit fail =>
    cases fail <;> try contradiction
    exact False.elim (Bool.noConfusion (delayed _ _ wp))
  | ask q f ih =>
    obtain ⟨a,r',m',b,served,clean,next⟩ :=
      answer (X := X) (k := k) (t := .running r false (.ask q f)) wp.1 wp.2
    obtain ⟨s,u,n,endAt,rest⟩ := ih a next
    refine ⟨s,u,n,endAt,fun current => .head (thread current (.answer served) trivial) ?_⟩
    specialize rest current
    rcases clean with rfl | flush
    · exact rest
    · exact .head (l := .background) ⟨User.Step.memory (i := 0) flush,rfl,rfl,trivial⟩ rest

#print axioms finish

end LeanExe.X86.Execution.SingleThread
