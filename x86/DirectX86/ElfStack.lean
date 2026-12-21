module

public import DirectX86.ElfMapping

@[expose] public section

namespace LeanExe.X86.Link
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Demo Execution Dispatch

set_option maxRecDepth 12000

variable {e : Disk} {im : ProcessImage} {boot : Boot} {os : Linux.Launch}
    {g : Elf.Segment} {addr len off flags : Nat} {kind : AccessKind} {X : Setting}

theorem Disk.below_stack (file : e.accepted = true) (h : im.Valid boot e.asFile os)
    (zero : e.zeroFill addr (len+1) = true) :
    addr+len < im.stackLow * pageBytes := by
  have info := inImage_of_valid file h
  obtain ⟨g,mem,_,_,low,high⟩ := clear_segment info zero
  have cover : g.contains (addr+len) = true :=
    (zero_of_segment (e := e) (by omega : g.addr+g.fileSize ≤ addr+len) (by omega)).1
  obtain ⟨_,_,_,above⟩ := h.segments _ _ mem cover
  rw [(static_image info h).1,Nat.zero_add] at above
  exact above

theorem stack_bounds (h : im.Valid boot e.asFile os) {n : Nat} (pos : 0 < n)
    (room : n ≤ os.stackBytes) :
    im.stackLow * pageBytes + n ≤ im.rsp ∧ im.rsp < im.stackTop ∧
      im.rsp < 2^47 ∧ im.rsp % 16 = 0 := by
  obtain ⟨l,layout⟩ := h.argBlock
  have low : im.stackLow * pageBytes + n ≤ im.rsp := by
    have := h.stackSize.2.2.1
    have := h.stackAbove
    unfold Linux.Launch.stackBytes pageBytes at *
    omega
  have high : im.rsp < im.stackTop := by
    have pos₀ : 0 < (Stack.argBlock l.stringsAddr os.args os.env im.auxv).length := by
      simp [Stack.argBlock,Encode.length_toBytes]
      omega
    have ok := layout.holdsArgBlock.2 0 pos₀
    rw [Nat.add_zero, List.getElem?_eq_getElem pos₀] at ok
    simp only [Bits.ofNat,Bits.toNat,BitVec.ofNat_toNat] at ok
    split at ok
    · exact ltb_iff.mp (by assumption)
    · contradiction
  obtain ⟨p,mapped⟩ := h.stack im.rsp (by omega) high
  have valid := h.low _ (by rw [mapped]; rfl)
  refine ⟨low,high,?_,layout.aligned⟩
  unfold pageBytes userPages at valid
  omega

theorem stack_word (h : im.Valid boot e.asFile os) (formed : WellFormed (im.machine boot os))
    (own : X.footprint = im.pages.space.footprint)
    (low : im.stackLow * pageBytes ≤ addr) (high : addr+8 ≤ im.stackTop) :
    ∃ w, word X (im.machine boot os).view addr w := by
  have apart : im.pages.space.Apart := formed.spaceApart rfl
  let bytes := (List.range 8).map fun k => (im.byteAt (addr+k)).getD 0
  have len : bytes.length = 8 := by simp [bytes]
  refine ⟨Bits.ofBytes 64 bytes,?_⟩
  rw [Execution.word,realize len]
  intro kind ok
  rw [own]
  refine ⟨fun k b at_k => ?_⟩
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp at_k
  rw [len] at bound
  have page := h.stack (addr+k) (by omega) (by omega)
  obtain ⟨a,found,allow⟩ := page.address (kind := kind) apart (by rcases ok with rfl|rfl <;> rfl)
  obtain ⟨a',read,_⟩ := page.address (kind := .read) apart rfl
  cases AddressSpace.address_unique found read
  refine ⟨a,found,?_,allow⟩
  change im.contents.get a = b
  simpa [bytes,ProcessImage.byteAt,read] using eq

#print axioms stack_bounds
#print axioms stack_word

end LeanExe.X86.Link
