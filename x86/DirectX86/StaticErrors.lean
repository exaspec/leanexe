module

public import DirectX86.IoTrace

@[expose] public section

namespace LeanExe.X86.StaticSum
open Demos Demos.RunningSum Verified.Wasi LeanExe.Wasi
open Demos.StreamFold (StreamPosition stdoutWords)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {good sys : System} {state : State} {before after : Guest}
    {trace : List LeanExe.Wasi.Event} {result : Outcome (ProcessStep State)}

def Failed (sys : System) (status : UInt64) (log : Log) :=
  ∃ prior op,
    let a := sys.answer prior op
    a.result.msb = true ∧ status = (if a.result = -28 then 51 else 29) ∧ log = prior ++ a.log

private theorem fromErrno {op : Operation} {f : Files}
    (bad : (sys.answer f.log op).result.msb = true) :
    (sys.answer f.log op).err ≠ 0 ∧
      Failed sys (sys.answer f.log op).err (f.extend (sys.answer f.log op)).log := by
  refine ⟨?_, f.log, op, bad, ?_, rfl⟩
  all_goals simp only [Answer.err, errorOf, bad, ↓reduceIte]; split <;> decide

private def Aborted (sys : System) (state : State) (before : Guest)
    (result : Outcome (ProcessStep State)) (after : Guest) :=
  ∃ code, result = .returned ⟨false, code, state⟩ ∧ Failed sys code after.world.log ∧
    stdoutWords after.events = stdoutWords before.events

private theorem splitWrite (faults : MayFail good sys)
    (exec : Exec (observedHost sys.streams) (RunningSum.writeStep state) before trace result after) :
    Exec (observedHost good.streams) (RunningSum.writeStep state) before trace result after ∨
      Aborted sys state before result after := by
  have code : RunningSum.writeStep state = .write .stdout (RunningSum.remainingOutput state)
      (fun r => .pure (RunningSum.afterWrite state r)) := rfl
  rw [code] at exec ⊢
  cases exec with
  | write_trap op => cases op.1
  | write_return op next =>
    cases next
    rcases faults before.world.log (.write .stdout (RunningSum.remainingOutput state)) with same | bad
    · left
      refine .write_return ⟨?_,op.2⟩ (.pure ..)
      simpa only [System.streams, System.oracle, same] using op.1
    · right
      obtain ⟨ne, failed⟩ := fromErrno (f := before.world) bad
      have eq := op.1
      simp only [System.streams, System.oracle, Prod.mk.injEq, Transfer.returned.injEq] at eq
      obtain ⟨⟨rfl,rfl⟩,world⟩ := eq
      refine ⟨_, ?_, world ▸ failed, ?_⟩
      · simp [RunningSum.afterWrite, writeResult, ne]
      · rw [op.2, StreamFold.stdoutWords_write_stdout]
        simp [Transfer.committed, Answer.count, moved, bad]

private theorem splitRead (faults : MayFail good sys)
    (exec : Exec (observedHost sys.streams) (RunningSum.readStep state) before trace result after) :
    Exec (observedHost good.streams) (RunningSum.readStep state) before trace result after ∨
      Aborted sys state before result after := by
  have code : RunningSum.readStep state = .read 4096
      (fun r => .pure (RunningSum.afterRead state (StreamFold.freshFill r))) :=
    StreamFold.bind_readStdin_fresh _
  rw [code] at exec ⊢
  cases exec with
  | read_reject bound _ => exact False.elim ((by decide : ¬ 2 ^ 32 ≤ (4096 : UInt64).toNat) bound)
  | read_trap _ op => cases op.1
  | read_return cap op size pref next =>
    cases next
    rcases faults before.world.log (.read 4096) with same | bad
    · left
      refine .read_return cap ⟨?_,op.2⟩ size pref (.pure ..)
      simpa only [System.streams, System.oracle, same] using op.1
    · right
      obtain ⟨ne, failed⟩ := fromErrno (f := before.world) bad
      have eq := op.1
      simp only [System.streams, System.oracle, Prod.mk.injEq, Transfer.returned.injEq] at eq
      obtain ⟨⟨rfl,rfl⟩,world⟩ := eq
      refine ⟨_, ?_, world ▸ failed, ?_⟩
      · simp [RunningSum.afterRead, StreamFold.freshFill, readReply, FillResult.of, ne]
      · rw [op.2, StreamFold.stdoutWords_read]

private theorem splitStep (faults : MayFail good sys)
    (exec : Exec (observedHost sys.streams) (RunningSum.step state) before trace result after) :
    Exec (observedHost good.streams) (RunningSum.step state) before trace result after ∨
      Aborted sys state before result after := by
  unfold RunningSum.step at exec ⊢
  split_ifs at exec ⊢
  · exact splitWrite faults exec
  · cases exec; exact .inl (.pure ..)
  · cases exec; exact .inl (.pure ..)
  · cases exec; exact .inl (.pure ..)
  · exact splitRead faults exec

def StreamResult (sys : System) (words : List UInt64) (normal code : UInt64)
    (written : List UInt64) (log : Log) : Prop :=
  (code = normal ∧ written = words) ∨ (Failed sys code log ∧ written <+: words)

open Demos.RunningSum.Termination
open Demos.StreamFold (observedStreamRep StreamFuture)

variable {L D : Nat} {input : List UInt8} {zeros : Log → Nat}
    {expected : List LeanExe.Bytes} {normal : UInt64} {p : StreamPosition}

private structure LiveStream (input : List UInt8) (zeros : Log → Nat) (L D : Nat)
    (expected : List LeanExe.Bytes) (normal : UInt64) (state : State) (p : StreamPosition)
    (world : Guest) : Prop where
  rep : observedStreamRep (represents input zeros) p world
  future : ∃ history, StreamFuture (limitSpec L D) (bufferState state) p history expected normal
  within : StreamFold.Within outputSize (bufferState state)

private theorem LiveStream.limit (h : LiveStream input zeros L D expected normal state p before) :
    LimitInv L D state p :=
  let ⟨_,f⟩ := h.future
  ⟨⟨_,_,_,f⟩, h.within⟩

private theorem LiveStream.emitted (h : LiveStream input zeros L D expected normal state p before) :
    stdoutWords before.events <+: StreamFold.outputWords expected := by
  obtain ⟨history, f⟩ := h.future
  have endEq := f.completion
  rw [StreamFold.bufferModel, StreamFold.Model.outcome_lines] at endEq
  rw [← (Prod.mk.inj endEq).1, StreamFold.outputWords, List.flatMap_append, ← h.rep.2]
  rw [← StreamFold.outputWords, f.output, List.append_assoc]
  exact ⟨_,rfl⟩

private def Tracks (sys : System) (input : List UInt8) (zeros : Log → Nat) (L D : Nat)
    (expected : List LeanExe.Bytes) (normal : UInt64)
    (g : ControlGhost StreamPosition) (cur : ProcessStep stateTy.denote) (world : Guest) :=
  ProcessStep.Rel (fun native flat => flat = sourceState native) g.1 cur ∧
  if g.1.running then LiveStream input zeros L D expected normal g.1.state g.2 world
  else StreamResult sys (StreamFold.outputWords expected) normal g.1.status
    (stdoutWords world.events) world.world.log

private abbrev shorter := ControlLt (fun p : StreamPosition => p.input.length) StreamPosition.zeroWrites

private theorem advance (ok : Reliable good input zeros) (faults : MayFail good sys)
    (small : D + 2 < UInt64.size) {g : ControlGhost StreamPosition}
    {cur : ProcessStep stateTy.denote}
    (inv : Tracks sys input zeros L D expected normal g cur before) (run : cur.running = true)
    {reply : Outcome (ProcessStep stateTy.denote)}
    (exec : Exec (observedHost sys.streams)
      (RunningSum.entry.action (RunningSum.io.program.funs RunningSum.io.pure.funs) cur.state)
      before trace reply after) :
    ∃ g' next, reply = .returned next ∧ Tracks sys input zeros L D expected normal g' next after ∧
      shorter g' g ∧ Sized L D g'.1.state := by
  obtain ⟨rel, pending⟩ := inv
  have running := rel.running.trans run
  rw [ite_eq_left running] at pending
  obtain ⟨out, action, related⟩ := (step_related _ _ rel.state).exec_back exec
  rcases splitStep faults action with same | ⟨err, rfl, failed, unchanged⟩
  · obtain ⟨history,f⟩ := pending.future
    obtain ⟨next, rfl⟩ := step_returned ok.stream.observed.progress pending.rep f.safe same
    cases related with
    | returned nextRel =>
      obtain ⟨mapped, step, relation⟩ := (buffer_step_related _).exec _ _ _ _ same
      cases relation with
      | returned vals =>
        obtain ⟨q,rep,go,done⟩ := StreamFold.streamFuture_step (limitSpec L D)
          ok.stream.observed pending.rep f step
        refine ⟨(next,q),_,rfl,⟨nextRel,?_⟩,?_,step_sized ok.stream small pending.limit pending.rep same⟩
        · cases active : next.running with
          | false =>
            obtain ⟨code,finished⟩ := done (vals.running.symm.trans active)
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact .inl ⟨vals.status.trans code, rep.2.symm.trans finished.output⟩
          | true =>
            obtain ⟨_,hist,fut⟩ := go (vals.running.symm.trans active)
            simp only [↓reduceIte]
            refine ⟨rep, ⟨hist,?_⟩, ?_⟩
            · simpa only [vals.state] using fut
            · simpa only [vals.state] using StreamFold.step_within kernel_outputSize pending.within step
        · unfold shorter ControlLt InvImage
          cases active : next.running <;> simp only [controlRank, active, running, ↓reduceIte]
          · exact Prod.Lex.left _ _ (show (0 : Nat) < 1 by decide)
          · refine Prod.Lex.right _ ?_
            simpa only [Termination.rank, vals.state] using (go (vals.running.symm.trans active)).1
  · cases related with
    | returned nextRel =>
      refine ⟨(⟨false,err,g.1.state⟩,g.2),_,rfl,⟨nextRel,.inr ⟨failed,?_⟩⟩,?_,pending.limit.sized small⟩
      · rw [unchanged]; exact pending.emitted
      · unfold shorter ControlLt InvImage
        simp only [controlRank, running, ↓reduceIte]
        exact Prod.Lex.left _ _ (show (0 : Nat) < 1 by decide)

open Verified LeanExe.Pipeline LeanExe.Runtime

private theorem Tracks.sized {g : ControlGhost StreamPosition} {cur : ProcessStep stateTy.denote}
    (h : Tracks sys input zeros L D expected normal g cur before)
    (run : cur.running = true) (small : D + 2 < UInt64.size) : Sized L D g.1.state := by
  have live := h.2
  rw [ite_eq_left (h.1.running.trans run)] at live
  exact live.limit.sized small

private theorem completes (ok : Reliable good input zeros) (faults : MayFail good sys)
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    (live : LiveStream input zeros L D expected normal RunningSum.initial p emptyFiles) :
    ∃ bound, ∀ fuel ≥ bound,
      ProcessTotalRunExited sys.streams stateTy (Tracks sys input zeros L D expected normal)
        (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env) := by
  have small := limitMemory_small (Nat.le_refl _) room
  have fits : D + 2 < UInt64.size := by omega
  have total := limitMemory_room L D
  have init := initialState emptyFiles
  have start := (limitCharges ok.stream (initial := initialStore emptyFiles)
    (heap := initialStaticHeap RunningSum.io.literalPool) (L := L) (D := D)
    (by rw [initial_memoryCap]) (by rw [initial_top, initial_memoryCap]; exact room)).beginRoom
  rw [← start_index]
  refine compiled_process_total_run RunningSum.io.program RunningSum.entry RunningSum.io.literalPool
    RunningSum.calls
    (compileWith_runtime RunningSum.io.pure.program RunningSum.io.pure.tables
      RunningSum.io.pure.wrappers RunningSum.io.literalPool)
    RunningSum.io.profile compactable compactForm compactClosed
    (Tracks sys input zeros L D expected normal) shorter (control_wellFounded _ _)
    (fun _ _ => stepCharge L D) beginCharge sys.sum_valid init.1 rfl init.2.2
    RunningSum.io.pool_apart init.2.1 ?_ (fun _ _ _ _ _ _ _ h => h.1)
  constructor
  · exact le_trans (Nat.le_add_right _ _) start
  · exact begin_prefix_bound (observedHost sys.streams) _
  · intro tr out w exec
    obtain ⟨cur, rfl, rel⟩ := control_begin_replies
      (rep := LiveStream input zeros L D expected normal RunningSum.initial)
      (Inv := fun _ _ => True) live trivial exec
    refine ⟨(⟨true,0,RunningSum.initial⟩,p),cur,rfl,⟨rel.1,rel.2.2.1⟩,?_⟩
    rw [rel.1.state]
    exact start
  · intro g cur world h run
    rw [h.1.state, initial_top, initial_memoryCap]
    change 4104 + 4 * stateTy.copyCost (sourceState g.1.state) + stepCharge L D ≤ _
    have copy := (h.sized run fits).copyCost
    omega
  · intro g cur world h run
    rw [h.1.state]
    exact step_prefix_bound (observedHost sys.streams) small (h.sized run fits) world
  · intro g cur world h run tr reply final exec
    obtain ⟨g',next,same,inv,less,sized⟩ := advance ok faults fits h run exec
    refine ⟨g',next,same,inv,less,?_⟩
    rw [h.1.state, inv.1.state, initial_top, initial_memoryCap]
    change 4104 + 4 * stateTy.copyCost (sourceState g.1.state) + stepCharge L D +
      stateTy.copyCost (sourceState g'.1.state) ≤ _
    have first := (h.sized run fits).copyCost
    have second := sized.copyCost
    omega

theorem StreamResult.status {words actual : List UInt64} {code : UInt64} {log : Log}
    (h : StreamResult sys words normal code actual log) (valid : normal = 0 ∨ normal = 28) :
    exitStatus code = code ∧ cleanStatus code.toUInt32 = code.toUInt32 ∧
      _root_.X86.Bits.slice code.toUInt32.toBitVec 0 8 = code.toUInt8.toBitVec := by
  rcases h with ⟨rfl,_⟩ | ⟨⟨prior,op,_,eq,_⟩,_⟩
  · rcases valid with rfl|rfl <;> decide
  · rw [eq]; split <;> decide

theorem stream_source {values : List Int} (ok : Reliable good input zeros)
    (faults : MayFail good sys) (bounds : InputBounds (input.map UInt8.toUInt64))
    (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    (parsed : InputValues (input.map UInt8.toUInt64) values normal) :
    ∃ bound final code, (∀ fuel ≥ bound, Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env =
      .Trap final exitTrap) ∧ final.host.world.exit = some code ∧
      StreamResult sys (cumulativeOutput values) normal code
        (stdoutWords final.host.events) final.host.world.log := by
  obtain ⟨outputs,folded,words⟩ := foldOutcome_input bounds parsed
  let p := position input zeros []
  have live : LiveStream input zeros L D outputs normal RunningSum.initial p emptyFiles := by
    refine ⟨⟨rfl,rfl⟩, ⟨[],?_⟩, StreamFold.Within.initial outputSize zero⟩
    have future := StreamFold.streamFuture_initial (limitSpec L D) zero p rfl
      ⟨zero_valid, Nat.zero_le _⟩ (limitRooms L D zero_valid bounds limits)
    have eq : StreamFold.Model.foldOutcome lineKernel zero (StreamFold.Model.lines p.input) =
      (outputs,normal) := folded
    rw [eq] at future
    exact future
  obtain ⟨bound,all⟩ := completes ok faults room live
  have endRun := all bound (Nat.le_refl bound)
  generalize exec : Wasm.run bound sum 23 (initial emptyFiles) [] sys.env = out at endRun
  cases out with
  | Trap final msg =>
    obtain ⟨rfl,g,cur,w,⟨rel,h⟩,stop,exit⟩ := endRun
    rw [ite_eq_right (by simp [rel.running,stop]), rel.status, words] at h
    have status := (h.status parsed.status).1
    have last : final.host.world = { w.world with exit := some (exitStatus cur.status) } := exit.1
    rw [status] at last
    refine ⟨bound,final,cur.status,?_,?_,?_⟩
    · intro k ge
      exact (Wasm.run_fuel_mono ge (by rw [exec]; simp)).trans exec
    · rw [last]
    · rw [StreamFold.stdoutWords_of_exit exit, last]; exact h
  | _ => exact endRun.elim

#print axioms stream_source

open Execution

open _root_.X86.User _root_.X86.Demo in
theorem bytes_prefix {log : Log} {values : List Int}
    (words : outputWords log <+: cumulativeOutput values) :
    Linux.output 1 log <+: stdout values := by
  have eq := words.map (fun w : UInt64 => w.toUInt8.toBitVec)
  simpa [outputWords, wordOfByte, cumulativeOutput, integerWords, stdout, raw,
    List.map_flatMap, Function.comp_def] using eq

open _root_.X86.User in
theorem StreamResult.bytes {log : Log} {values : List Int} {code : UInt64}
    (result : StreamResult sys (cumulativeOutput values) normal code (outputWords log) log) :
    (code = normal ∧ Linux.output 1 log = stdout values) ∨
      (Failed sys code log ∧ Linux.output 1 log <+: stdout values) := by
  rcases result with ⟨same,out⟩ | ⟨bad,pre⟩
  · exact .inl ⟨same,bytes_output out⟩
  · exact .inr ⟨bad,bytes_prefix pre⟩

end LeanExe.X86.StaticSum
