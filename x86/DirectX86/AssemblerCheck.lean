import DirectX86.Module

namespace LeanExe.X86.Native.Check

def sample : Build Unit := do
  let start ← fresh
  let done ← fresh
  mark start
  raw (binaryBytes .add)
  jcc 4 done
  jump start
  mark done
  raw [0xc3]

def checks : Except String Unit := do
  let (_, b) ← sample.run {}
  let bytes ← checkedLink b
  unless bytes.data == #[0x48,1,0xc8,0x0f,0x84,5,0,0,0,0xe9,0xf2,0xff,0xff,0xff,0xc3] do
    throw s!"wrong displacement or add encoding: {repr bytes.data}"
  unless (checkedLink { b with labels := #[some 1, some 14] }).isOk == false do
    throw "branch into an instruction"
  if (checkedLink b #[1]).isOk then throw "entry inside an instruction"
  if (checkedLink b #[bytes.size]).isOk then throw "entry past last instruction"
  -- Both labels are valid instruction starts, but the second write to
  -- the same field would silently change the first branch.
  if (checkedLink { b with links := b.links.push (5, 0) }).isOk then
    throw "clobbered branch displacement"
  if (link { b with labels := #[] }).isOk then throw "unbound label"
  if (boundaries ⟨#[0x48,0xb8,0]⟩).isOk then throw "truncated movabs"

  let fn : Wasm.Function := { params := [.i64], results := [.i64], body := [.localGet 0] }
  let (_, f) ← (compileFunction { funcs := [fn] } 0 fn 4096).run { labels := #[none] }
  let text ← checkedLink f #[0]
  let accepts := fun bytes => Image.frameOK ⟨bytes, #[0]⟩ 0 fn 0
  unless accepts text do throw "valid frame rejected"
  -- All mutations below leave well-formed x86 instructions in place.
  if accepts (put32 text 1 32) then throw "undercharged frame"
  if accepts (put32 text 34 8) then throw "short reservation"
  if accepts (put32 text (text.size - 16) 32) then throw "wrong refund"
  if accepts (put32 text (text.size - 9) 8) then throw "wrong stack adjustment"

#eval IO.ofExcept checks

end LeanExe.X86.Native.Check
