module

public import DirectX86.ReadSignal

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

variable {ω : Type} {W : World interface ω} {i : Nat} {goal : TraceSpec interface}
    {f : Footprint} {S : Scope} {v : View interface State} {u : UserRegs}
    {Q : UserRegs → View interface State → Prop}

variable {ptr count result : U64} {bs bytes : List Byte} {pins : List Pin}

theorem read_fits (size : bs.length = result.toNat) (enough : bs.length ≤ count.toNat) :
    wellFormedReply anyResult (readArgs ptr count) ⟨result,[bs],none⟩ = true := by
  simp [wellFormedReply,anyResult,readArgs,lentWord,receiver,outAtLeast,OutBuffer.fits,
    totalSize,leb_iff,enough,← size]

private theorem tracked {g : State → State} {c : State → M SyscallReply}
    {k : SyscallReply → M UserRegs} {s : State} {room : Option Nat}
    (fixed : g v.kernel = v.kernel) (granted : v.Intact S.linux pins)
    (next : KernelProgWp f S.linux W goal i Q
      ((readingSignals i 0 s room (c v.kernel)).bind k) pins v) :
    KernelProgWp f S.linux W goal i Q
      ((readingSignals i 0 s room ((getModifyState g).bind c)).bind k) pins v := by
  exact change_wp (g := g) fixed ⟨granted,id⟩ next

theorem waiting_wp {k : SyscallReply → M UserRegs} {room : Option Nat}
    (p : Ready v.kernel i) (granted : v.Intact S.linux pins)
    (reply : Exchange W goal i (readRequest count)
      (fun a => wellFormedReply anyResult (readArgs ptr count) a = true) v
      (fun a _ => a = ⟨result,[bs],none⟩))
    (next : KernelProgWp f S.linux W goal i Q
      ((unmarshal (readArgs ptr count) unmodelled (some ⟨result,[bs],none⟩)).bind k)
        pins (v.answered i (readRequest count) ⟨result,[bs],none⟩)) :
    KernelProgWp f S.linux W goal i Q
      ((readingSignals i 0 v.kernel room
        (drainThenSend i readRow anyResult (readArgs ptr count))).bind k) pins v := by
  refine tracked (g := id) rfl granted ?_
  simp only [p.singleThreaded,p.stores.1,sendAndReceive,
    Bool.not_false,Bool.and_true,↓reduceIte]
  refine tracked (g := expose i) (ite_eq_left (beq_iff_eq.2 p.single)) granted ?_
  simp only [p.uncut]
  refine read_exchange (room := room) p granted reply ?_
  rintro a _ rfl
  exact next

def received (v : View interface State) (i : Nat) (ptr count result : U64)
    (bs : List Byte) : View interface State :=
  {v.answered i (readRequest count) ⟨result,[bs],none⟩ with
    mem := v.kernel.space.store v.mem ptr.toNat bs}

theorem scatter_wp (buffer : PointsTo v.kernel.space f v.mem .write ptr.toNat bytes)
    (size : count.toNat = bytes.length) (enough : bs.length ≤ count.toNat)
    (p : Ready v.kernel i) (granted : v.Intact S.linux pins)
    (post : Resumed Q (returned u result) (received v i ptr count result bs)) :
    KernelProgWp f S.linux W goal i Q
      ((unmarshal (readArgs ptr count) unmodelled (some ⟨result,[bs],none⟩)).bind
        fun a => syscallReturn i u a.result)
      pins (v.answered i (readRequest count) ⟨result,[bs],none⟩) := by
  have prefixMap := buffer.take bs.length
  have len : (bytes.take bs.length).length = bs.length := List.length_take_of_le (size ▸ enough)
  have rights := grants_one (S := S) (v := v) prefixMap
  have writes := prefixMap.writes
  rw [len] at rights writes
  refine ⟨?_,?_,?_⟩
  · change v.Grants S.linux [⟨ptr,(bs.take count.toNat).length,.write⟩]
    rwa [List.take_of_length_le enough]
  · change f.Writes (Buffer.loc ⟨ptr,(bs.take count.toNat).length,.write⟩ v.kernel.space)
    rwa [Buffer.loc_eq,List.take_of_length_le enough]
  · change KernelProgWp _ _ _ _ _ _ (syscallReturn i u result) pins
      {v.answered i (readRequest count) ⟨result,[bs],none⟩ with
        mem := v.mem.write ((Buffer.loc ⟨ptr,(bs.take count.toNat).length,.write⟩
          v.kernel.space).zip (bs.take count.toNat))}
    rw [List.take_of_length_le enough,Buffer.loc_eq]
    exact finish_wp p.toPlain granted post

theorem read_wp (t : Transfer u.gpr 0 0 ptr count) (p : Ready v.kernel i)
    (buffer : PointsTo v.kernel.space f v.mem .write ptr.toNat bytes)
    (size : count.toNat = bytes.length) (enough : bs.length ≤ count.toNat)
    (reply : Exchange W goal i (readRequest count)
      (fun a => wellFormedReply anyResult (readArgs ptr count) a = true) v
      (fun a _ => a = ⟨result,[bs],none⟩))
    (post : Resumed Q (returned u result) (received v i ptr count result bs)) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp t.rax p.reads rfl ?_
  obtain ⟨number,fd,rfl,rfl,low⟩ := t
  rw [dispatch,callNumber,number]
  refine toWord_wp (perform_wp (use := .outReceived 2) (size ▸ refuses_held buffer :) ?_)
  erw [fd,p.send low]
  have granted := grants_one (S := S) buffer
  rw [← size] at granted
  refine ⟨granted,fun _ _ => ?_⟩
  rw [KernelProg.bind_assoc]
  refine waiting_wp p (granted.pin (pins := []) rfl) reply ?_
  exact scatter_wp buffer size enough p (granted.pin (pins := []) rfl) post

#print axioms waiting_wp
#print axioms read_wp

end LeanExe.X86.StaticSum.Kernel
