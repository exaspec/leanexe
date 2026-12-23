module

public import DirectX86.StoreTail

/-! One native store through either successor of the guard. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def storeOK (bytes : List Byte) (pos i : Nat) (off : UInt32) (d : U64) : Bool :=
  checksHead bytes pos i off && guards bytes (pos+31) d && storesTail bytes (pos+40) i

theorem store_inside {bytes : List Byte} {i : Nat} {off : UInt32} {d : U64}
    (ok : storeOK bytes 0 i off d = true) (pre post : List Byte) :
    storeOK (pre ++ (bytes ++ post)) pre.length i off d = true := by
  simp only [storeOK, checksHead, guards, storesTail, Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,h⟩,j,k⟩,⟨l,m⟩,n⟩ := ok
  exact ⟨⟨⟨⟨⟨⟨⟨⟨matches_inside a pre post, matches_inside b pre post⟩, matches_inside c pre post⟩,
    matches_inside e pre post⟩, matches_inside f pre post⟩, matches_inside g pre post⟩,
    matches_inside h pre post⟩, matches_inside j pre post, matches_inside k pre post⟩,
    ⟨matches_inside l pre post, matches_inside m pre post⟩, matches_inside n pre post⟩

theorem store_choose {X : Setting} {r : IntRegs} {v : MachineView} {start pos n i pages : Nat}
    {code : List Byte} {sp d : U64} {ws : Words} {a off : UInt32}
    (init : At X start code sp n ws pos r v)
    (lt : i < n) (value : ws i = a.toUInt64) (count : PageCount X r v pages)
    (fits : pages ≤ 65536) (target : (pc start (pos+40) + d).toNat < 2^47)
    (ok : storeOK code pos i off d = true) :
    Reaches X (fun b w => w = v ∧ b.rip = nextPC start (pos+31) d a off 8 pages ∧
      preserve r b ∧ b.gpr.get .rax = sum a off) 9 r v := by
  simp only [storeOK, Bool.and_eq_true] at ok
  refine Reaches.bind (k := 2) (head init lt value count ok.1.1) ?_
  rintro c _ ⟨rfl, rip, saved, ax, cx, dx⟩
  have mem := init.2.2
  refine (route mem.text mem.low ok.1.2 target rip fits cx dx).mono ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, saved, ax⟩

theorem store_success {X : Setting} {r : IntRegs} {v : MachineView} {start pos n i pages : Nat}
    {code : List Byte} {sp d base old : U64} {ws : Words} {a off : UInt32}
    (init : At X start code sp n ws pos r v)
    (lt : i+1 < n) (value : ws i = a.toUInt64) (count : PageCount X r v pages)
    (fits : pages ≤ 65536) (target : (pc start (pos+40) + d).toNat < 2^47)
    (ok : storeOK code pos i off d = true)
    (safe : a.toNat + off.toNat + 8 ≤ pages * 65536)
    (data : Destination X v (r.gpr.get .r12) (sum a off) sp n start code.length base old) :
    Reaches X (fun b w => At X start code sp n ws (pos+55) b w ∧
      preserve r b ∧ Stored X (sum a off + base) (ws (i+1)).toBitVec v w) 12 r v := by
  refine Reaches.bind (k := 3) (store_choose init (by omega) value count fits target ok) ?_
  rintro c w ⟨same, rip, saved, ax⟩
  subst w
  have next : c.rip = pc start (pos+40) := by
    rw [rip, nextPC]
    exact ite_eq_right (Nat.not_lt.mpr safe)
  have atTail : At X start code sp n ws (pos+40) c v :=
    ⟨next, (saved .rsp (by decide) (by decide) (by decide)).trans init.2.1, init.2.2⟩
  have mapped : Destination X v (c.gpr.get .r12) (c.gpr.get .rax) sp n start code.length base old := by
    rw [ax, saved .r12 (by decide) (by decide) (by decide)]
    exact data
  simp only [storeOK, Bool.and_eq_true] at ok
  refine (store_tail atTail lt mapped ok.2).mono ?_
  rintro b w ⟨atEnd, kept, stored⟩
  rw [ax] at stored
  exact ⟨atEnd, fun g h j k => (kept g h j).trans (saved g h j k), stored⟩

#print axioms store_choose
#print axioms store_success

end LeanExe.X86.Bounds
