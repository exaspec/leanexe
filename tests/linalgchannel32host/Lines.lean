import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Host

/-! The host program of the binary32 channel contraction on the cases of a manifest.  Each line of
the manifest names four files that hold contiguous binary32 tensors, `W`, `b`, `lo`, and `hi`, and
the dimensions `m`, `n`, `s`.  The program reads each file's bytes as words, eight bytes to a word
in little-endian order with a last partial word filled with zeros, passes the file's byte count
with them, and prints, for each case, either `rejected` or the session lines of `hostCmds` for the
kernel named `k`, followed by `expect` and the words of `chanAffine32` of the unpacked arrays, and
then `end`.  Run with `lake env lean --run tests/linalgchannel32host/Lines.lean MANIFEST`. -/

open Library.Numerics.LinearAlgebra.Interval.Channel32
open Library.Numerics.LinearAlgebra.Interval.Channel32Host

/-- The bytes as little-endian words, the last partial word filled with zeros. -/
def wordsOf (b : ByteArray) : Array UInt64 :=
  Array.ofFn (n := (b.size + 7) / 8) fun i =>
    (List.range 8).foldr (fun k acc =>
      acc * 256 + (if 8 * i.val + k < b.size then (b.get! (8 * i.val + k)).toUInt64 else 0)) 0

def main (args : List String) : IO Unit := do
  let manifest ← IO.FS.lines args[0]!
  for row in manifest do
    match row.splitOn " " with
    | [w, b, lo, hi, m, n, s] =>
      let wb ← IO.FS.readBinFile w
      let bb ← IO.FS.readBinFile b
      let lob ← IO.FS.readBinFile lo
      let hib ← IO.FS.readBinFile hi
      let W := wordsOf wb
      let B := wordsOf bb
      let LO := wordsOf lob
      let HI := wordsOf hib
      let m := m.toNat!.toUInt64
      let n := n.toNat!.toUInt64
      let s := s.toNat!.toUInt64
      match hostCmds W wb.size.toUInt64 B bb.size.toUInt64 LO lob.size.toUInt64 HI
          hib.size.toUInt64 m n s with
      | none => IO.println "rejected"
      | some cmds =>
        for c in cmds do IO.println (c.line "k")
        let r := chanAffine32 (unpack32 W (m * n)) (unpack32 B m) (unpack32 LO (s * n))
          (unpack32 HI (s * n)) m n s (m * s)
        IO.println s!"expect {" ".intercalate (r.toList.map toString)}"
      IO.println "end"
    | _ => throw (IO.userError s!"bad manifest line: {row}")
