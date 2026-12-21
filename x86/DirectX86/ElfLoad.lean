module

public import DirectX86.StaticBoot

@[expose] public section

open X86 X86.User X86.Demo

namespace LeanExe.X86.Link
open Execution Dispatch

/-- Loader assumptions on a fixed-address image.  The offsets, bytes,
permissions and zero-fill ranges come from the program headers. -/
structure Loaded (e : Disk) (X : Setting) (v : MachineView) : Prop where
  apart : v.kernel.space.Apart
  exec : ∀ addr len off, e.mapped addr len 5 = some off →
    PointsTo v.kernel.space X.footprint v.mem .execute addr ((e.bytes off len).map UInt8.toBitVec)
  read : ∀ addr len off, e.mapped addr len 4 = some off →
    PointsTo v.kernel.space X.footprint v.mem .read addr ((e.bytes off len).map UInt8.toBitVec)
  data : ∀ addr len off, e.mapped addr len 6 = some off →
    mapped X v addr ((e.bytes off len).map UInt8.toBitVec)
  clear : ∀ addr len, e.zeroFill addr len = true →
    ∀ i, i < len → mapped X v (addr+i) [0]

variable {X : Setting} {v : MachineView} {e : Disk} {a : Nat} {bs : List Byte}

theorem Loaded.text (h : Loaded e X v) (fixed : e.fixed a 5 bs = true) :
    PointsTo v.kernel.space X.footprint v.mem .execute a bs := by
  obtain ⟨off, found, same⟩ := Disk.fixed_bytes fixed
  exact same ▸ h.exec _ _ _ found

theorem Loaded.const (h : Loaded e X v) (fixed : e.fixed a 4 bs = true) :
    PointsTo v.kernel.space X.footprint v.mem .read a bs := by
  obtain ⟨off, found, same⟩ := Disk.fixed_bytes fixed
  exact same ▸ h.read _ _ _ found

theorem Loaded.mutable (h : Loaded e X v) (fixed : e.fixed a 6 bs = true) :
    mapped X v a bs := by
  obtain ⟨off, found, same⟩ := Disk.fixed_bytes fixed
  exact same ▸ h.data _ _ _ found

theorem Loaded.words (h : Loaded e X v) {ws : List U64}
    (fixed : e.fixed a 6 (ws.flatMap Bits.toBytes) = true) {i : Nat} {x}
    (found : ws[i]? = some x) : word X v (a+8*i) x := by
  have ready := h.mutable fixed
  clear fixed
  induction ws generalizing i a with
  | nil => simp at found
  | cons w ws ih =>
    rw [List.flatMap_cons] at ready
    cases i with
    | zero =>
      cases found
      exact (mapped.slice ready).1
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (8*i), ← Nat.add_assoc]
      exact ih found (mapped.slice ready).2

end LeanExe.X86.Link

namespace LeanExe.X86.StaticSum
open Dispatch Execution Link

structure Launch (e : Disk) (X : Setting) (top : Nat) (x : Machine) : Prop where
  mapped : Loaded e X x.v
  stack : Stack top
  slots : ∀ addr, (site top).stackLow ≤ addr → addr % 8 = 0 → addr+8 ≤ top+16 →
    ∃ w, word X x.v addr w
  policy : Budget.restartSafe X.config
  cpu : ∀ i, (X.config.cfg.cpu i).features .sse41 = true
  rip : x.a.rip = Bits.ofNat 64 (e.read 24 8)
  sp : x.a.gpr.get .rsp = Bits.ofNat 64 (top+16)
  df : x.a.flags.df = false
  fp : x.f.standard

variable {e : Disk} {im : Native.Image} {X : Setting} {top : Nat} {x : Machine}

theorem Launch.bootMemory (run : Launch e X top x) (disk : Layout e im) :
    BootMemory X top x.v := by
  have al := run.stack.aligned
  have bound := run.stack.room
  have clear := run.mapped.clear _ _ disk.bss
  refine ⟨run.mapped.apart, ⟨run.mapped.text disk.code, by decide +kernel⟩,
    run.mapped.const disk.start, ?_, run.slots _ ?_ ?_ ?_⟩
  · exact mapped.append (clear 4096 (by decide)) (clear 4097 (by decide))
  · change top-budget-8 ≤ top-8
    omega
  · omega
  · omega

def atGuest (top : Nat) (x : Machine) (y : Machine) :=
  AfterCall top (pushed x.v top (x.a.gpr.get .rbp)) y.a y.v ∧ y.f = x.f

theorem Launch.toGuest (run : Launch e X top x) (disk : Layout e im) {α : Type}
    {host : Request α → Machine → (Machine → Prop) → Prop} :
    Runs X host (atGuest top x) [] x := by
  have al := run.stack.aligned
  obtain ⟨old, slot⟩ := run.slots (top+8) (by change top-budget-8 ≤ _; omega)
    (by omega) (by omega)
  have rip := run.rip
  rw [disk.rip] at rip
  exact of_path (boot run.stack (run.bootMemory disk) rip run.sp run.df slot) x.f

#print axioms Launch.toGuest

end LeanExe.X86.StaticSum
