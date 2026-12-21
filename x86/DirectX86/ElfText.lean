module

public import DirectX86.Artifact

/-! The text extent is encoded inside the final section table. Recover
it from equality of two objects without assuming equal descriptor sizes. -/

@[expose] public section

namespace LeanExe.X86.Native.Object

private theorem next_byte (width x : Nat) :
    le (width+1) x = x.toUInt8 :: le width (x / 256) := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 8]

theorem le_injective {width x y : Nat} (small : x < 256^width) (other : y < 256^width)
    (eq : le width x = le width y) : x = y := by
  induction width generalizing x y with
  | zero =>
    rw [Nat.pow_zero] at small other
    omega
  | succ n ih =>
    rw [next_byte, next_byte, List.cons.injEq] at eq
    rw [Nat.pow_succ] at small other
    have high := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr small)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr other) eq.2
    have low := congrArg UInt8.toNat eq.1
    change x % 256 = y % 256 at low
    omega

set_option maxRecDepth 6000 in
/-- The two sh_size fields are 64 bytes apart. The second is followed
by 24 more bytes in the record and four 64-byte section records. -/
theorem elf_lengths (code info : ByteArray) :
    ∃ pre mid post : List UInt8, mid.length = 56 ∧ post.length = 280 ∧
      (elf code info).data.toList = pre ++ (q code.size ++ (mid ++ (q info.size ++ post))) := by
  have layout (hdr gap middle : ByteArray) (rodata : Nat) (rest : List UInt8)
      (size : rest.length = 256) :
      ∃ pre mid post : List UInt8, mid.length = 56 ∧ post.length = 280 ∧
        (hdr ++ code ++ pack [gap, middle, block
          (List.replicate 64 0 ++ shdr 1 1 6 64 code.size 16 ++
           shdr 7 1 2 rodata info.size 8 ++ rest)]).data.toList =
          pre ++ (q code.size ++ (mid ++ (q info.size ++ post))) := by
    refine ⟨hdr.data.toList ++ code.data.toList ++ gap.data.toList ++ middle.data.toList ++
      List.replicate 64 0 ++ words [1,1] ++ longs [6,0,64],
      words [0,0] ++ longs [16,0] ++ words [7,1] ++ longs [2,0,rodata],
      words [0,0] ++ longs [8,0] ++ rest, rfl, ?_, ?_⟩
    · rw [List.length_append, List.length_append, size]
      rfl
    · simp only [ByteArray.toList_data_append, pack_contents, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have contents (xs : List UInt8) : (block xs).data.toList = xs := rfl
      rw [contents]
      simp only [shdr, longs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  unfold elf envelope
  let gap := List.replicate ((8 - code.size % 8) % 8) (0 : UInt8)
  apply layout _ _ _ (64 + code.size + gap.length)
  rfl

theorem elf_fits (a b : ByteArray) (lt : (elf a b).size < 2^64) :
    a.size < 256^8 ∧ b.size < 256^8 := by
  obtain ⟨head, tail, _, contents⟩ := elf_payload a b
  have width := congrArg List.length contents
  simp only [List.length_append, Array.length_toList] at width
  change (elf a b).size = _ + a.size + _ + b.size + _ at width
  change a.size < 2^64 ∧ b.size < 2^64
  omega

theorem elf_injective {code info other data : ByteArray}
    (small : (elf code info).size < 2^64)
    (eq : elf code info = elf other data) : code = other ∧ info = data := by
  obtain ⟨a1, a2⟩ := elf_fits code info small
  obtain ⟨b1, b2⟩ := elf_fits other data (eq ▸ small)
  obtain ⟨left, mid, tail, u, n, a⟩ := elf_lengths code info
  obtain ⟨right, inner, rest, v, m, b⟩ := elf_lengths other data
  rw [eq, b] at a
  have fields := List.append_inj_right' a (by simp [q, le, n, m, u, v])
  obtain ⟨first, remaining⟩ := List.append_inj fields rfl
  have second := List.append_inj_left (List.append_inj_right remaining (v.trans u.symm)) rfl
  have text := le_injective b1 a1 first
  have desc := le_injective b2 a2 second
  obtain ⟨pre, post, plen, before⟩ := elf_payload code info
  obtain ⟨head, suffix, hlen, after⟩ := elf_payload other data
  rw [eq, after] at before
  simp only [List.append_assoc] at before
  have bytes := List.append_inj_right before (hlen.trans plen.symm)
  obtain ⟨codeEq, more⟩ := List.append_inj bytes (by
    rw [Array.length_toList, Array.length_toList]; exact text)
  have records := List.append_inj_right more (by rw [text])
  have infoEq := List.append_inj_left records (by
    rw [Array.length_toList, Array.length_toList]; exact desc)
  exact ⟨ByteArray.ext (Array.toList_inj.mp codeEq.symm),
    ByteArray.ext (Array.toList_inj.mp infoEq.symm)⟩

#print axioms le_injective
#print axioms elf_lengths
#print axioms elf_injective

end LeanExe.X86.Native.Object
