module

public import DirectX86.StateHost
public import DirectX86.CompletedCall
public import DirectX86.InfoMemory
public import DirectX86.StateSource

@[expose] public section

namespace LeanExe.X86.StateModule
open Wasm Wasm.SmallStep Execution

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

variable (st : Store Unit)

def request (st : Store Unit) (v : UInt64) : Request Unit := ⟨0, st, [.i64 v]⟩

theorem host_call (v : UInt64) :
    replayCall sample host 16 st [.i64 v] 8 =
      some ⟨.done [.i64 (1+v*2)], st, [request st v], []⟩ := by rfl

theorem after_host :
    replayCall sample host 17 st [] 16 =
      some ⟨.done [.i32 2, .i32 0x3f800000], st, [request st 0], []⟩ := by rfl

theorem exported_import :
    replayCall sample host 2 st [.i32 0xffffffff] 4 =
      some ⟨.done [.f32 0x3f800000, .i32 0x00112233], st,
        [⟨2, st, [.i32 0xffffffff]⟩], []⟩ := by rfl

theorem failed_import :
    replayCall sample host 19 st [] 4 =
      some ⟨.trapped (.host "fail"), st, [⟨1, st, []⟩], []⟩ := by rfl

def mixedCalls : List StepKind :=
  [.instruction (.call 4), .administrative .returnFromCall]

def prefixValues (v : UInt32) : List Value :=
  if v = 0 then [.i64 88, .i64 111, .i32 444, .f64 0x8000000000000000]
  else [.i64 88, .i64 222, .i32 333, .f64 0x7ff8123456789abc]

theorem prefix_call (v : UInt32) :
    replayCall sample host 5 st [.i32 v] 24 =
      some ⟨.done (prefixValues v).reverse, st, [], mixedCalls⟩ := by
  obtain ⟨⟨⟨_|n, _⟩⟩⟩ := v <;> rfl

abbrev fresh := Native.Object.Info.initial sample ()

theorem read_word {im : Native.Image} {n : Nat} (cost : charge sample im 7 ≤ n)
    (addr : UInt32) (within : addr.toNat + 8 ≤ st.mem.pages * 65536) :
    Completes sample im host 7 st [.i32 addr] n [] st (.done [.i64 (st.mem.read64 addr)]) := by
  let beginAt := activate host.env st ⟨[.i32 addr], [], []⟩ [.localGet 0, .load64 0] 1
  let endAt := finalState host.env st (.done [.i64 (st.mem.read64 addr)])
  let frames := [allocate sample im 7]
  have fits : [charge sample im 7].sum ≤ n := by simpa using cost
  refine ⟨⟨beginAt, frames⟩, ⟨endAt, frames⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
  dsimp only [beginAt, activate]
  refine .cons (xs := []) (ys := []) fits (.step (.localGet (value := .i32 addr) rfl)) ?_
  refine .cons (xs := []) (ys := []) fits
    (.step (.load64 (logicalAddress := addr.toNat) (physicalAddress := addr)
      (store := machineStore sample host.env st) (offset := 0) rfl within)) ?_
  refine .cons (xs := []) (ys := []) fits (.step .finish) ?_
  simp only [UInt32.add_zero]
  exact .nil fits

theorem read_overlap {im : Native.Image} (cost : charge sample im 7 = 48) :
    Completes sample im host 7 fresh [.i32 3] 48 [] fresh (.done [.i64 0x032a01]) := by
  rw [← show fresh.mem.read64 3 = 0x032a01 by decide +kernel]
  exact read_word fresh cost.le 3 (by decide +kernel)

#print axioms host_call
#print axioms after_host
#print axioms exported_import
#print axioms failed_import
#print axioms prefix_call
#print axioms read_overlap

end LeanExe.X86.StateModule
