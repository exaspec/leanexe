module

public import DirectX86.TransferLog
public import DirectX86.DispatchExit

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Verified.Wasi Verified.Wasi.OracleHost LeanExe.Wasi

structure Files where
  log : Log
  exit : Option UInt64

def Files.status (f : Files) : UInt32 :=
  match f.exit with
  | some code => cleanStatus code.toUInt32
  | none => 126

abbrev Guest := Observed Files

def Files.extend {op : Operation} (f : Files) (a : Answer op) :=
  {f with log := f.log ++ a.log}

def System.oracle (sys : System) : Oracle Files where
  read f cap :=
    let ans := sys.answer f.log (.read cap)
    (.returned ans.err (bytesOfList ans.input), f.extend ans)
  write f out bs :=
    let ans := sys.answer f.log (.write out bs)
    (.returned ans.err ans.count, f.extend ans)
  exit f code := (none, {f with exit := some code})

def System.streams (sys : System) : LeanExe.Wasi.Host Files where
  exited := Files.exit
  read f cap r g := sys.oracle.read f cap = (r, g)
  write f out bs r g := sys.oracle.write f out bs = (r, g)
  exit f code g := g = {f with exit := some code}
  exitTrap _ _ _ _ := False
  read_bound := by
    intro f cap r g h
    let a := sys.answer f.log (.read cap)
    change (Transfer.returned a.err (bytesOfList a.input), f.extend a) = _ at h
    cases h
    refine ⟨?_, a.err_small⟩
    change (bytesOfList a.input).data.size ≤ _
    rw [bytesOfList_size, a.size, ite_eq_left (by rfl)]
    exact a.bound
  write_bound := by
    intro f out bs r g h
    let a := sys.answer f.log (.write out bs)
    change (Transfer.returned a.err a.count, f.extend a) = _ at h
    cases h
    refine ⟨?_, a.err_small⟩
    change a.count.toNat ≤ _
    rw [a.count_eq]
    exact a.bound
  read_exited := by intro f cap r g h; cases h; rfl
  write_exited := by intro f out bs r g h; cases h; rfl
  exit_recorded := by intro f code g h; cases h; rfl
  exitTrap_exited := by intro _ _ _ _ h; exact h.elim

theorem System.sound (sys : System) : sys.oracle.Sound sys.streams where
  read _ _ := rfl
  write _ _ _ := rfl
  exit := by intro f code after h; cases h; rfl
  exitTrap := by intro f code msg after h; cases h

def System.env (sys : System) : Wasm.HostEnv Guest :=
  {funcs := [readFn sys.oracle, writeFn sys.oracle, exitFn sys.oracle]}

theorem System.valid (sys : System) {m : Wasm.Module}
    (imports : m.imports = ABI.imports) :
    sys.env.Satisfies m (hostSpec sys.streams) := by
  have eq : OracleHost.env sys.oracle sys.streams sys.sound m = sys.env := by
    unfold OracleHost.env Wasm.HostRegistry.envFor
    rw [imports]
    rfl
  rw [← eq]
  exact env_satisfies _ _ sys.sound _ imports

theorem sum_imports : sum.imports = ABI.imports := rfl

theorem System.sum_valid (sys : System) :
    sys.env.Satisfies sum (hostSpec sys.streams) := sys.valid sum_imports

#print axioms System.sum_valid

end LeanExe.X86.StaticSum
