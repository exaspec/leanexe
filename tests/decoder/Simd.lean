import Verified.Wasi.ReflectValidity
import LeanExe.Encoding.Grouped

namespace Wasm.Encoding.SimdTest

def body : Program :=
  [.localGet 1, .localGet 0, .localGet 1, .v128Load 128, .vBinOp (.fMul .f64x2),
   .localTee 2, .v128Store 16,
   .block 0 1 [.localGet 2, .localGet 1, .v128LoadSplat 64 127, .vBinOp (.fAdd .f64x2),
     .localGet 0, .vBinOp (.fSub .f64x2)] [] [.v128]]

def sample : Wasm.Module :=
  let ty : Wasm.FuncType := {params := [.v128, .i32], results := [.v128]}
  { types := [ty]
    gcTypes := [{comp := .func ty}]
    memory := some {pagesMin := 1}
    funcs := [{ params := [.v128, .i32]
                locals := [.v128, .v128]
                results := [.v128]
                body := body
                typeIdx := some 0 }] }

run_cmd Verified.Wasi.Reflect.emitValidity `sample ``sample

theorem bytes : (program body).toOption.map Subtype.val = some
    [0x20, 1, 0x20, 0, 0x20, 1, 0xfd, 0, 0, 0x80, 1, 0xfd, 0xf2, 1,
     0x22, 2, 0xfd, 11, 0, 16, 0x02, 0x7b, 0x20, 2, 0x20, 1, 0xfd, 10, 0, 127,
     0xfd, 0xf0, 1, 0x20, 0, 0xfd, 0xf1, 1, 0x0b] := by
  decide +kernel

theorem roundTrip : ∃ bytes, encode sample = .ok bytes ∧ decode bytes = .ok sample :=
  round_trip sample (by simp [sample, Decoder.maxLocals]) (by decide +kernel)

theorem padded_add : Decoder.Parses (Decoder.instructions.decodeOther 0xfd) [0xf0, 0x81, 0]
    (.vBinOp (.fAdd .f64x2)) := by
  have zero : Spec.Unsigned 18 [0] 0 := .terminal 18 0 (by decide) (by decide) (by decide)
  have one : Spec.Unsigned 25 [0x81, 0] 1 := .next 18 0x81 [0] 0 (by decide) (by decide) zero
  have op : Spec.Unsigned 32 [0xf0, 0x81, 0] 240 :=
    .next 25 0xf0 [0x81, 0] 1 (by decide) (by decide) one
  exact Decoder.parses_vector (body := []) op (Decoder.Parses.pure' _)

theorem max_offset : Decoder.Parses (Decoder.instructions.decodeOther 0xfd)
    [0, 4, 0xff, 0xff, 0xff, 0xff, 15] (.v128Load 4294967295) :=
  Decoder.parses_vector_memory 0 (by decide) 4 (by decide) .v128Load rfl
    (.intro [4] [0xff, 0xff, 0xff, 0xff, 15] 4 _
      (unsigned_correct 32 4 (by decide) (by decide)) (by decide)
      (unsigned_correct 32 4294967295 (by decide) (by decide)))

def invalidMemarg (bs : List UInt8) : Bool :=
  match (Decoder.instructions.decodeOther 0xfd).run bs with
  | .error (.invalid _) => true
  | _ => false

theorem invalid : [[0, 5, 0], [10, 4, 0], [11, 5, 0], [11, 0, 0x80, 0x80, 0x80, 0x80, 16]].all
    invalidMemarg = true := by decide +kernel

def malformedOpcode (bs : List UInt8) : Bool :=
  match (Decoder.instructions.decodeOther 0xfd).run bs with
  | .error (.malformed _) => true
  | _ => false

theorem malformed : [[], [0xf0], [0xf0, 0x81, 0x80, 0x80, 16]].all malformedOpcode = true := by
  decide +kernel

#print axioms sample.validity
#print axioms bytes
#print axioms roundTrip
#print axioms padded_add
#print axioms max_offset
#print axioms invalid
#print axioms malformed

end Wasm.Encoding.SimdTest
