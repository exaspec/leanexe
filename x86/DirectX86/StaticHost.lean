module

public import DirectX86.SysOracle
public import DirectX86.InstanceCells

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Verified.Wasi Demos.StreamFold

def privateAt (i : Nat) :=
  (base ≤ i ∧ i < base + hostText.length) ∨ (exitWord ≤ i ∧ i < exitWord + 4)

structure Consistent (X : Setting) (z : Guest) (v : MachineView) : Prop where
  code : HostCode X v
  status : mapped X v exitWord (bytes32 z.world.status)
  log : v.trace = z.world.log
  output : outputWords v.trace = stdoutWords z.events

def failure (msg : String) : UInt32 :=
  if msg = exitTrap then 256
  else if msg = "host: fd_read memory range is invalid" ∨
          msg = "host: fd_write memory range is invalid" then 2 else 5

def System.host (sys : System) (X : Setting) : Host Guest where
  env := sys.env
  world := Consistent X
  admits _ := True
  privateByte := privateAt
  failure := failure
  nonzero := by intro msg; unfold failure; split_ifs <;> decide

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image}
    {v w : MachineView} {z : Guest}

theorem System.stable (sys : System) (X : Setting) : (sys.host X).stable X := by
  intro z v w before _ trace keep
  change Consistent X z v at before
  refine ⟨⟨keep before.code.held (fun i lo hi => .inl ⟨lo, hi⟩), before.code.low⟩,
    ?_, trace.trans before.log, by rw [trace, before.output]⟩
  exact fun k ok => keep (before.status k ok) (fun i lo hi => .inr ⟨lo, hi⟩)

def emptyFiles : Guest := ⟨⟨[], none⟩, []⟩

theorem Launch.consistent {e : Link.Disk} {top : Nat} {x : Machine}
    (run : Launch e X top x) (disk : Layout e im) (clean : x.v.trace = []) :
    Consistent X emptyFiles (initialized top x) := by
  have room := run.stack.room
  refine ⟨⟨run.writes.keep (run.mapped.text disk.code) ?_, by decide +kernel⟩,
    fun k ok => run.writes.keep (run.mapped.mutable disk.status k ok) ?_, clean, ?_⟩
  · intro i mem
    change 0x401000 ≤ i ∧ i < 0x401000 + 311 at mem
    change ¬(top-8 ≤ i ∨ i = 0x41b5e0 ∨ i = 0x41b5e0+1)
    omega
  · intro i mem
    change 0x41a5b0 ≤ i ∧ i < 0x41a5b0 + 4 at mem
    change ¬(top-8 ≤ i ∨ i = 0x41b5e0 ∨ i = 0x41b5e0+1)
    omega
  · rw [run.writes.trace, clean]
    rfl

theorem placed_private {e : Link.Disk} {top : Nat} (stack : Stack top) (disk : Layout e im)
    (sys : System) (X : Setting) :
    ∀ r ∈ (site top).regions sum im, PrivateDisjoint (sys.host X) r := by
  have room := stack.room
  intro r inside i lo hi
  change ¬privateAt i
  have lt : hostText.length = 311 := by decide +kernel
  unfold privateAt
  rw [lt]
  simp only [Site.regions, site, Instance.regions, List.mem_cons, List.not_mem_nil, or_false,
    disk.length, guestSize, cap, globals_length] at inside
  rcases inside with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Site.stack, Site.args, guest, base, exitWord,
    show layout.base.toNat = 0x41a540 from rfl, show layout.globals.toNat = 0x41a5c0 from rfl,
    show layout.heap.toNat = 0x41a5e0 from rfl] at lo hi ⊢
  all_goals omega

theorem Launch.start {e : Link.Disk} {top : Nat} {x y : Machine}
    (run : Launch e X top x) (disk : Layout e im) (clean : x.v.trace = [])
    (sys : System) (arrived : atGuest top x y) :
    Start sum im X (site top) (sys.host X) 23 (initial emptyFiles) [] y := by
  have mem : y.v = initialized top x := arrived.1.1
  exact ⟨(run.ready disk arrived emptyFiles).toPrepared, by rw [arrived.2]; exact run.fp,
    mem.symm ▸ run.consistent disk clean, trivial, placed_private run.stack disk sys X⟩

#print axioms Launch.start
#print axioms System.stable

end LeanExe.X86.StaticSum
