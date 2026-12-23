module

public import DirectX86.RefStore
public import DirectX86.ReadWrite

/-! Complete native path through a marked slot whose child is live.
The count must be one and the header tag must match. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {m : Wasm.Module} {s : Snapshot α} {n : Nat}
  {one two three : List UInt8}

def Snapshot.child (s : Snapshot α) := s.st.mem.read64 (loadIndex s.ws + 0)
def Snapshot.selected (s : Snapshot α) : Words :=
  checkedChild (reloaded (loaded s.skip.ws s.child)).words

def Snapshot.header (s : Snapshot α) (back : UInt64) := low32 (s.child - back)
def Snapshot.pending (s : Snapshot α) : Words := newPending (afterCount (afterMagic s.selected))
def Snapshot.changes (s : Snapshot α) :=
  {s.st with mem := s.st.mem.write64 (s.header 40 + 0) (s.ws 2)}

def Snapshot.linked (s : Snapshot α) : Snapshot α :=
  ⟨s.changes, s.ps, ((s.ls.set 9 (.i64 s.child)).set 0 (.i64 1)).set 1 (.i64 s.child), s.pending⟩

structure Live (s : Snapshot α) : Prop where
  nonzero : s.child ≠ 0
  magicSafe : (s.header 48).toNat + 8 ≤ s.st.mem.pages * 65536
  countSafe : (s.header 40).toNat + 8 ≤ s.st.mem.pages * 65536
  tag : s.st.mem.read64 (s.header 48 + 0) = refMagic
  one : s.st.mem.read64 (s.header 40 + 0) = 1

def selectedCode (one two three : List UInt8) :=
  (maskPrefix ++ (one ++ two ++ three)) ++ nullPrefix

def liveCode (one two three : List UInt8) := selectedCode one two three ++ releaseBytes

theorem live_head (setBit : bit (s.ws 7) (s.ws 9) ≠ 0) (nz : s.child ≠ 0)
    (read : ReadStep m slotFrame s.ps s.ls n s.skip.ws one two three)
    (room : 16 ≤ n) (fits : s.st.mem.pages ≤ 65536)
    (safe : (loadIndex s.ws).toNat + 8 ≤ s.st.mem.pages * 65536) :
    Reads n (tested s.ws) s.selected (selectedCode one two three) 69
      (sum (loadIndex s.ws) 0) s.st.mem.pages s.child 6201 := by
  have before := marked (tested s.ws) (show 15 ≤ n by omega) setBit
  let ws := (reloaded (loaded s.skip.ws s.child)).words
  have a := (push14 ws (show 15 ≤ n by omega) (x := 0) (by decide +kernel)).append
    (unequal13 _ (by omega))
  have b : Interval n ws s.selected nullPrefix 11 := by
    refine a.append (take_if (i := 13) (len := 651) (by omega) ?_ rfl (by decide +kernel))
    change (neq s.child 0).toUInt64 = 1
    rw [neq, ite_eq_right nz]
    rfl
  have all := ((read.2 s.st {} 0 [] fits safe).2.prepend before).append b
  rw [show maskPrefix.length = 171 from rfl, childDelta] at all
  exact all

def Snapshot.requests (s : Snapshot α) : Requests :=
  [(sum (loadIndex s.ws) 0, s.child), (sum (s.header 48) 0, refMagic),
    (sum (s.header 40) 0, 1)]

theorem live_path (setBit : bit (s.ws 7) (s.ws 9) ≠ 0) (live : Live s)
    (read : ReadStep m slotFrame s.ps s.ls n s.skip.ws one two three)
    (room : 16 ≤ n) (fits : s.st.mem.pages ≤ 65536)
    (safe : (loadIndex s.ws).toNat + 8 ≤ s.st.mem.pages * 65536)
    (size : (selectedCode one two three).length = 448) :
    ReadWrite n (tested s.ws) s.linked.ws (liveCode one two three) 172
      s.requests (sum (s.header 40) 0) s.st.mem.pages 1 (s.ws 2).toBitVec 6201 := by
  have sel := live_head setBit live.nonzero read room fits safe
  have tag := magic_read m s.st s.selected (show 15 ≤ n by omega) fits live.magicSafe live.tag
  have count := count_read m s.st (afterMagic s.selected) (show 15 ≤ n by omega)
    fits live.countSafe live.one
  have link := set_pending m s.st (afterCount (afterMagic s.selected)) (show 15 ≤ n by omega)
    fits live.countSafe
  have tail := (link.start.prepend count (by rw [count_length])).prepend tag (by rw [magic_length])
  rw [liveCode, releaseBytes, List.append_assoc magicBytes]
  exact tail.prepend sel (by rw [size])

#print axioms live_head
#print axioms live_path

end LeanExe.X86.Loop
