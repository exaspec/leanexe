module

public import Demos.ATC.LedgerWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled ledger.  The exports take and return only words. -/

namespace Demos.ATC.Ledger.Words

open LeanExe.Pipeline

verified_compile (exports := [observe, gather, start, tally, propose, reconcile]) compiled :=
  [slotOk, ownerOk, codeOk, rank, worseCode, gather, worstOf, start, tally, observe, propose,
   reconcile]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Ledger.Words.compiled.module

end Demos.ATC.Ledger.Words
