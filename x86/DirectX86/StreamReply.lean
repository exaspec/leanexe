module

public import DirectX86.StreamWorld

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open LeanExe.Wasi Execution

variable {sys : System} {v : View interface State} {cap : UInt64}
    {observe : Log → Prop} {status : Bits 32} {ptr : U64} {out : Output} {bs : LeanExe.Bytes}

theorem receive_limit (a : Answer (.read cap)) : (raw a.input).length ≤ cap.toNat := by
  rw [raw_length]
  have size : a.input.length = moved a.result := by simpa [Operation.number] using a.size
  rw [size]
  exact a.bound

theorem receive_fit (a : Answer (.read cap)) :
    wellFormedReply anyResult (readArgs ptr cap.toBitVec)
      ⟨a.result,[raw a.input],none⟩ = true := by
  have len : (raw a.input).length = moved a.result := by
    rw [raw_length]; simpa [Operation.number] using a.size
  have le : (raw a.input).length ≤ cap.toBitVec.toNat := receive_limit a
  by_cases neg : a.result.msb
  · have errno := a.errno.trans neg
    simp [wellFormedReply,anyResult,readArgs,lentWord,receiver,outAtLeast,OutBuffer.fits,
      totalSize,leb_iff,errno]
    exact raw_length _ ▸ receive_limit a
  · exact read_fits (by simpa [moved,neg] using len) le

theorem read_answer :
    Exchange (streams sys) (outcome observe status) 0 (readRequest cap.toBitVec)
      (fun a => wellFormedReply anyResult (readArgs ptr cap.toBitVec) a = true) v
      (fun a _ => a = readReply sys v.trace cap) :=
  exchange (a := readReply sys v.trace cap) (by
    simp only [readRequest,reply,↓reduceIte,true_and,UInt64.ofBitVec_toBitVec]) (receive_fit _) rfl

def sent (out : Output) (bs : LeanExe.Bytes) :=
  writeRequest out.fd.toBitVec (Bits.ofNat 64 bs.data.size) (raw bs.data.data.toList)

theorem sent_fit (a : Answer (.write out bs)) :
    Sent (raw bs.data.data.toList).length ⟨a.result,[],none⟩ := by
  refine ⟨rfl,?_⟩
  rw [raw_length,Array.length_toList]
  by_cases neg : a.result.msb
  · exact .inl (a.errno.trans neg)
  · exact .inr (by simpa [moved,neg,Operation.requested] using a.bound)

theorem write_answer (fit : bs.data.size < 2^64) :
    Exchange (streams sys) (outcome observe status) 0 (sent out bs)
      (Sent (raw bs.data.data.toList).length) v
      (fun a w => a = writeReply sys v.trace out bs ∧ w = v.answered 0 (sent out bs) a) := by
  refine exchange (a := writeReply sys v.trace out bs) ?_ (sent_fit _) ⟨rfl,rfl⟩
  have low : (Bits.ofNat 64 bs.data.size).toNat = (raw bs.data.data.toList).length := by
    rw [raw_length, Array.length_toList]
    exact Nat.mod_eq_of_lt fit
  have openFd : out.fd.toBitVec = 1 ∨ out.fd.toBitVec = 2 := by
    cases out <;> decide
  simp only [sent,writeRequest,reply,low,openFd,↓reduceIte,and_self,pack_raw]
  cases out <;> rfl

#print axioms read_answer
#print axioms write_answer

end LeanExe.X86.StaticSum.Kernel
