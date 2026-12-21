module

public import DirectX86.DepthLimit
public import DirectX86.StaticRun

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Verified.Wasi.OracleHost

set_option maxRecDepth 60000
set_option maxHeartbeats 3500000

def charges (idx : Nat) :=
  [0, 0, 0, 112, 160, 304, 640, 320, 784, 592, 512, 688, 2384, 5072, 2592,
    2512, 80, 112, 112, 1856, 2080, 2960, 512, 608][idx]?.getD 0

def peak (idx : Nat) :=
  [0, 0, 0, 112, 160, 416, 752, 320, 944, 1536, 624, 1104, 3920, 8992, 2752,
    2672, 80, 112, 112, 4608, 4752, 11952, 1616, 12560][idx]?.getD 0

theorem noThrow (sys : System) : Depth.NoThrow sys.env := by
  intro i fn found st args t tag vs thrown
  have mem := List.mem_of_getElem? found
  simp only [System.env, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change readInvoke sys.oracle st args = _ at thrown
    unfold readInvoke at thrown
    split at thrown
    · dsimp only at thrown
      split at thrown <;> contradiction
    · contradiction
  · change writeInvoke sys.oracle st args = _ at thrown
    unfold writeInvoke at thrown
    split at thrown
    all_goals first | contradiction | unfold writeOutput at thrown
    all_goals dsimp only at thrown; split at thrown <;> contradiction
  · change exitInvoke sys.oracle st args = _ at thrown
    unfold exitInvoke at thrown
    split at thrown <;> contradiction

theorem graph : Depth.inspect sum peak charges 128 = true := by decide +kernel

theorem live_bound {im : Native.Image} (bytes : Depth.costs sum im charges = true)
    (sys : System) (a : Source Guest) (entry : beginCall sum im sys.env 23 (initial emptyFiles) [] a) :
    Within sum im 12560 a :=
  (Depth.of_checks graph bytes).within (by exact Nat.le_refl _) (noThrow sys)
    (by decide +kernel) (by decide +kernel) entry

theorem budgeted {im : Native.Image} (bytes : Depth.costs sum im charges = true)
    (sys : System) : Budgeted im sys := by
  intro a entry n xs last path
  exact Nat.le_trans (live_bound bytes sys a entry n xs last path) (by decide)

#print axioms budgeted

end LeanExe.X86.StaticSum
