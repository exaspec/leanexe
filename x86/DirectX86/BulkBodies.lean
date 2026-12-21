module

public import DirectX86.BulkFrame
public import DirectX86.InputCopy
public import DirectX86.BodyCases
public import DirectX86.QuietAfter

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep Dispatch Slot
open Native Native.Interval Native.Interval.Stays Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X} {fn : Wasm.Function}

theorem Copies.compact (which : directFrame fn = false) : Copies e X fn := by
  intro v size debit stop s origin F a b st ws y args locals cap seen room valid types len here src inputs
  have arity := types.length
  rw [locals,List.length_append,← arity] at cap
  have full : typed (args ++ fn.locals.map ValueType.zero) v.frame.locals :=
    locals.symm ▸ types.append (typed.zero valid)
  simp only [fillLocals,which,Bool.false_eq_true,↓reduceIte] at seen
  obtain ⟨_,after,start,more⟩ := seen.split (raw_t _) (by preserve)
  have parts : Seen v
      ((if !fn.params.isEmpty then raw ([0xb9] ++ Native.word fn.params.length ++ copyWords)
        else pure ()) >>= fun _ =>
          if !fn.locals.isEmpty then raw ([0x31,0xc0,0xb9] ++ Native.word fn.locals.length ++ zeroWords)
          else pure ()) after () b := by
    split <;> rename_i h <;> simpa only [h,Bool.false_eq_true,↓reduceIte,pure_bind] using more
  obtain ⟨_,mid,read,zero⟩ := parts.split (by range_steps) (by range_steps)
  obtain ⟨head,pos⟩ := start.raw
  refine Quiet.after (here.startInputs head) ?_
  rintro r w ⟨first,rfl,di,si⟩
  rw [← show after.code.size = a.code.size+3 from pos] at first
  have start : ∃ us, AtWords us 0 args ∧ ∃ steps,
      Reaches X (fun a v' => InFrame F st us mid.code.size ⟨a,v',y.f⟩ ∧
        a.gpr.get .rdi = addr F.layout.bp args.length) steps r y.v := by
    split at read
    · rename_i pos
      simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff] at pos
      have := List.length_pos_iff.mpr pos
      obtain ⟨bytes,off⟩ := read.raw
      rw [← arity] at bytes
      obtain ⟨us,reps,run⟩ := first.readInputs bytes (si.trans src) di inputs
        (by omega) (by omega) (by omega)
      rw [off]
      exact ⟨us,reps,_,run⟩
    · rename_i empty
      have nil : fn.params = [] := by simpa using empty
      have : args = [] := List.length_eq_zero_iff.mp (by rw [arity,nil]; rfl)
      subst args
      obtain ⟨_,rfl⟩ := read.pure
      refine ⟨ws,fun _ _ h => by simp at h,0,first,?_⟩
      simpa [addr,disp,Bits.ofNat] using di
  obtain ⟨us,reps,k,run⟩ := start
  refine Quiet.after run ?_
  rintro a v' ⟨next,ptr⟩
  split at zero
  · rename_i pos
    simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff] at pos
    obtain ⟨bytes,off⟩ := zero.raw
    rw [off]
    refine Quiet.reaches (next.zeroLocals bytes ptr (List.length_pos_iff.mpr pos)
      (by omega)) fun b u done => ?_
    exact ⟨_,done,full,reps.zero valid⟩
  · rename_i empty
    have nil : fn.locals = [] := by simpa using empty
    obtain ⟨_,rfl⟩ := zero.pure
    apply Quiet.same
    refine ⟨_,next,full,?_⟩
    change AtWords us 0 (args ++ fn.locals.map ValueType.zero)
    simpa [nil] using reps

theorem Outputs.many (large : 1 < c.view.frame.results.length) : Outputs c := by
  intro st ws vs y here fit
  obtain ⟨a,b,d,t,entry,seen,clear,jump⟩ := c.exits.finish
  rw [← entry] at here
  have nonempty : (!c.view.frame.results.isEmpty) = true :=
    by
      simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff]
      exact List.length_pos_iff.mp (by omega)
  have multi : (c.view.frame.results.length == 1) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  simp only [resultCopy,nonempty,multi,Bool.false_eq_true,↓reduceIte] at seen
  obtain ⟨_,_,slot,write⟩ := seen.split (slot_t _) (by preserve)
  obtain ⟨_,_,lt,pos⟩ := slot.slot
  obtain ⟨copy,off⟩ := write.raw
  rw [pos] at copy off
  obtain ⟨ok,vals⟩ := stack_values fit
  have len : vs.reverse.length = c.view.frame.results.length := by simpa using fit.length
  have cap := Nat.le_trans (Nat.le_of_eq len) c.results
  have := c.room
  rw [← len] at copy
  refine ⟨9+6*vs.reverse.length,?_⟩
  rw [show 9+6*vs.reverse.length+1 = 7+(6*vs.reverse.length+1+2) by omega]
  refine (here.writeOutputs copy vals (by omega) cap (by omega)).bind ?_
  rintro r w ⟨endAt,stored⟩
  rw [← show b.code.size = a.code.size+34 from off] at endAt
  exact endAt.leave (clear.zero jump c.exits.exit) stored (typed.rev ok) cap

theorem Results.all : Results e X := by
  intro c _
  by_cases short : c.view.frame.results.length ≤ 1
  · exact Outputs.short short
  · exact Outputs.many (Nat.lt_of_not_ge short)

#print axioms Copies.compact
#print axioms Outputs.many
#print axioms Results.all

end LeanExe.X86.Execution.Sim
