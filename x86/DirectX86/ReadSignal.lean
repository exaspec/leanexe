module

public import DirectX86.ReadRow

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

variable {ω : Type} {W : World interface ω} {i : Nat} {goal : TraceSpec interface}
    {f : Footprint} {S : Scope} {v : View interface State} {u : UserRegs}
    {Q : UserRegs → View interface State → Prop}
variable {s : State} {room : Option Nat}

def record (i : Nat) (s : State) (room : Option Nat) : Reading := ⟨i,0,s.fds,room,[]⟩

def waiting (i : Nat) (s : State) (room : Option Nat) :=
  setReading i [record i s room] s

def reportsRead (i : Nat) (s : State) (room : Option Nat) (a : SyscallReply) (y : State) :=
  let r := (y.readings.find? (·.thread == i)).getD (record i s room)
  admitIf (fun b => r.fits y b || room.isNone || y.dying || y.refuses b.result) a
    (setReading i [] y)

def checkedRead (i : Nat) (s : State) (room : Option Nat) (fits : SyscallReply → Bool)
    (a : SyscallReply) (y : State) :=
  (admitIf fits a y).bind (orRefusal (reportsRead i s room) a)

theorem Ready.report (p : Ready s i) (a : SyscallReply) :
    reportsRead i s room a (waiting i s room) = some s := by
  have found : (waiting i s room).readings = [record i s room] := by
    simp [waiting,setReading,p.unread]
  have clear : setReading i [] (waiting i s room) = s := by
    unfold setReading
    rw [found]
    simp [record,waiting,setReading]
    change {s with readings := []} = s
    rw [← p.unread]
  have kind : (record i s room).kind (waiting i s room) = none := (p.inherited 0).1
  unfold reportsRead
  rw [found,clear]
  have e : (record i s room).thread = i := rfl
  simp [e,Reading.fits,kind,admitIf]

theorem Ready.checked (p : Ready s i) (fits : SyscallReply → Bool) (a : SyscallReply) :
    checkedRead i s room fits a (waiting i s room) = admitIf fits a s := by
  simp only [checkedRead,admitIf]
  split
  · simp only [Option.bind_some,orRefusal,p.report]
    rfl
  · rfl

variable {count : U64} {pins : List Pin}
def readRequest (count : U64) :=
  Request.syscall .read [.value 0, .output count.toNat, .value count] false

theorem read_exchange {fits : SyscallReply → Bool}
    {P : SyscallReply → View interface State → Prop}
    {k : Option SyscallReply → M UserRegs} (p : Ready v.kernel i)
    (granted : v.Intact S.linux pins)
    (x : Exchange W goal i (readRequest count) (fun a => fits a = true) v P)
    (rest : ∀ a, fits a = true → P a (v.answered i (readRequest count) a) →
      KernelProgWp f S.linux W goal i Q (k (some a)) pins
        (v.answered i (readRequest count) a)) :
    KernelProgWp f S.linux W goal i Q
      (.ask (.send (readRequest count) (setReading i [record i v.kernel room])) fun _ =>
       .ask (.receive (readRequest count) (checkedRead i v.kernel room fits)
         (·.signalPending i)) k) pins v := by
  refine ⟨⟨x.asked,granted,fun _ => switchTo_alone p.stores.2⟩,p.calm,fun w reach =>
    ⟨x.due w reach,fun due => ?_,fun a y _ check sent => ?_⟩⟩
  · obtain ⟨a,h,_,ok⟩ := x.offered w reach due
    exact ⟨a,_,_,(p.checked fits a).trans (admitIf_some.mpr ⟨h,rfl⟩),ok⟩
  · change checkedRead i v.kernel room fits a (waiting i v.kernel room) = some y at check
    obtain ⟨h,rfl⟩ := admitIf_some.mp ((p.checked (room := room) fits a).symm.trans check)
    obtain ⟨ok,next⟩ := x.answered a h ⟨_,_,reach,sent⟩
    exact ⟨⟨ok,granted,fun _ => switchTo_alone p.stores.2⟩,rest a h next⟩

#print axioms read_exchange
end LeanExe.X86.StaticSum.Kernel
