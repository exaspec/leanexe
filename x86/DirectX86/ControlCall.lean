module

public import DirectX86.ControlRun
public import DirectX86.ExecutionWindow

/-! Use actual call and return instructions as a step in a control proof.
Keep the caller's locals and live operand suffix, and recover the entire
caller slot array after the status test. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {α : Type} {m : Module} {host : HostEnv α} {st : Store α}
  {fuel idx k : Nat} {s : Locals} {tail : List Value} {args : Words} {y : UInt64}

theorem continued_result (h : Continues m idx k args y)
    (top : s.values = (arguments k args).reverse ++ tail)
    (ends : exec fuel m st s [.call idx] host ≠ .OutOfFuel) :
    exec fuel m st s [.call idx] host =
      .Fallthrough st {s with values := .i64 y :: tail} := by
  obtain ⟨extra, more⟩ := h
  rw [← exec_fuel_mono (show fuel ≤ fuel+extra+2 by omega) ends]
  obtain ⟨ps, ls, vs⟩ := s
  change vs = _ at top
  subst vs
  rw [more fuel st host ps ls tail [], exec]

variable {X : Setting} {a : IntRegs} {v : MachineView} {next p balance low : U64}
  {start slots slot count steps : Nat} {code : List Byte} {ws : Words} {Q : Post α}

theorem call (run : Reaches X (Continued X a v next p balance low start slots slot
      count code ws m idx k) (steps+1) a v)
    (top : s.values = (arguments k (fromSlot ws slot)).reverse ++ tail)
    (land : ∀ y b w,
      Returned X a v next p (addr (a.gpr.get .rsp) slot) balance low count
        (fromSlot ws slot) y b w →
      Cells X start code (b.gpr.get .rsp) slots (put ws slot y) w →
      Continues m idx k (fromSlot ws slot) y →
      Q (.Fallthrough st {s with values := .i64 y :: tail}) b w) :
    Follows X (exec fuel m st s [.call idx] host) Q a v := by
  intro ends
  refine .more run ?_
  rintro b w ⟨y, ret, cells, cont⟩
  rw [continued_result cont top ends]
  exact .done (land y b w ret cells cont)

theorem window_call {fn : Function} {i pos base off target : Nat} {o e : Disk}
    {entries : Array Nat} {sp frame delta : U64} {saves scratch tmp : Words} {bytes : List Byte}
    (correct : CorrectAt m o e entries pos i fn) (atFn : m.funcs[i]? = some fn)
    (dest : entries[m.imports.length+i]? = some target) :
    let idx := m.imports.length+i
    let len := (entries[idx+1]?.getD (o.length 1)) - target
    let size := readWord o.text (target+34)
    let q := addr (a.gpr.get .rsp) slot
    let arg := fromSlot ws slot
    Window X a v bytes base off target slot delta →
    PreparedCall e (pos+target) len size (size/8) X (prepare a slot) v (base+target)
      count sp frame p q balance saves arg scratch →
    Temporaries e (pos+target) len (extraWords m idx fn) X v (base+target)
      count sp frame p q low tmp →
    base+off+24 ≤ start+code.length →
    CallerFrame X a v start slots slot count code ws p low →
    Budget.restartSafe X.config → readWord o.text (target+1) ≤ balance.toNat →
    fn.numParams ≤ count →
    s.values = (arguments fn.numParams arg).reverse ++ tail →
    (∀ y b w, Returned X a v (pc (base+off) 24) p q balance low count arg y b w →
      Cells X start code (b.gpr.get .rsp) slots (put ws slot y) w →
      Continues m idx fn.numParams arg y →
      Q (.Fallthrough st {s with values := .i64 y :: tail}) b w) →
    Follows X (exec fuel m st s [.call idx] host) Q a v := by
  intro idx len size q arg site ready temp cover caller policy paid room top land
  obtain ⟨steps, win⟩ := correct.window atFn dest
  exact call ((win site ready temp cover caller).2 policy paid room) top land

#print axioms continued_result
#print axioms call
#print axioms window_call

end LeanExe.X86.Native.Control
