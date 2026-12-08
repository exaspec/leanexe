module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Proof
public import Library.Numerics.LinearAlgebra.Interval.Channel32.Ptx
public import LeanExe.PTX.Launch

@[expose] public section

/-!
The host program of the binary32 channel contraction on `leanexe-cuda-host session`, and its
theorem.  A command of the session makes a buffer of 64-bit words (`words NAME u64:…`), makes an
output (`output NAME N`: the word `N` followed by `N` zeros), or launches the kernel of
`chanAffine32` in blocks of 64 threads with named buffers at its parameters and the output after
them (`run KERNEL BLOCKS OUT IN…`).  `Cmd.exec` gives these commands their meaning on a store of
named buffers, as `Demos/Gpt32/Exec.lean` does for the GPT-2 kernels: a launch leaves the output of
its sequential run, `Launch.seq`, and `Cmd.AllMeet` states for each launch, from the store that the
commands before it leave, the statement of the PTX memory model, `Launch.Meets`.  The session
loads the kernel's image with `kernel NAME PATH` before these commands, and the theorems cover the
image that `ptxas` compiles from `ptxChanAffine32Kernel` under the trusted base's PTX rows.

`hostCmds` takes the four tensors, each packed eight bytes to a word with its byte count, and the
dimensions `m`, `n`, `s`, checks them with `check32`, converts each tensor with `unpack32` into the
kernel's buffer, and gives the commands that load the buffers and the dimensions, make the output
of `t = m s` elements, and launch `(t + 63) / 64` blocks; it gives `none` when the check
fails.  `chanAffine32_host` states that the commands run from any store, that the launch meets the
memory model, that the output holds `t` followed by the words of `chanAffine32` of the unpacked
arrays, that the tensors have the shape's byte counts and the unpacked arrays hold their elements,
and that the words meet `Meets`, whose premise `Shaped` the unpacked arrays meet by construction.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host

open Library.Numerics.LinearAlgebra.Interval.Channel32
open LeanExe.PTX
open Verified.PTX (LaunchSeq)

/-! ### The launch of the kernel -/

/-- The words of a binary32 array as a kernel argument. -/
abbrev floatWords (xs : Array Float32) : Array UInt64 := xs.map fun x => x.toBits.toUInt64

theorem args_eq (W b lo hi : Array Float32) (m n s t : UInt64) :
    chanAffine32Args W b lo hi m n s t =
      [.array (floatWords W), .array (floatWords b), .array (floatWords lo),
        .array (floatWords hi), .word m, .word n, .word s, .word t] := rfl

theorem kinds_eq : chanAffine32Ptx.spec.kinds =
    [.array, .array, .array, .array, .word, .word, .word, .word] := by decide +kernel

theorem count_eq : chanAffine32Ptx.spec.count = .param 7 := rfl

/-- The arguments of a launch fit the kernel when the arrays and the count `t` lie below
`2^29`. -/
theorem chanAffine32_fits (W b lo hi : Array Float32) (m n s t : UInt64)
    (hW : W.size < 2 ^ 29) (hb : b.size < 2 ^ 29) (hlo : lo.size < 2 ^ 29)
    (hhi : hi.size < 2 ^ 29) (ht : t.toNat < 2 ^ 29) :
    chanAffine32Ptx.spec.Fits (chanAffine32Args W b lo hi m n s t) t.toNat := by
  rw [args_eq]
  refine ⟨?_, ?_, ?_, ht⟩
  · rw [kinds_eq]; rfl
  · intro ys h
    simp only [List.mem_cons, LeanExe.Source.Arg.array.injEq, reduceCtorEq, List.mem_nil_iff,
      or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simpa
  · rw [count_eq]
    simp

/-- **The sequential launch.**  A launch of the PTX kernel with at least `size` threads, under the
premises of `Verified.PTX.Compiled.launch_value`, reaches the end of its sequential run with the
output `size` followed by the words of `chanAffine32`, and distinct threads store to distinct
words. -/
theorem chanAffine32_seq (W b lo hi : Array Float32) (m n s t : UInt64) (size : ℕ)
    (fits : chanAffine32Ptx.spec.Fits (chanAffine32Args W b lo hi m n s t) size)
    (ys : Array UInt64) (hys : ys.size = size) (blocks block : ℕ) (hb : 0 < block)
    (hb32 : block < 2 ^ 32) (hbl : blocks < 2 ^ 32) (hcover : size ≤ blocks * block)
    (hthreads : blocks * block < 2 ^ 60) :
    LaunchSeq ptxChanAffine32Kernel (chanAffine32Args W b lo hi m n s t) size ys blocks block
      (chanAffine32 W b lo hi m n s t) := by
  have h := chanAffine32Ptx.launch_value _
    (.cons W (.cons b (.cons lo (.cons hi (.cons m (.cons n (.cons s (.cons t .nil))))))))
    _ (compiled.chanAffine32.denote_eq W b lo hi m n s t) size fits ys hys blocks block hb hb32 hbl
    hcover hthreads
  rw [chanAffine32_encoding, Array.map_id] at h
  exact h

/-! ### The commands of the session -/

/-- A command of `leanexe-cuda-host session`: a buffer of 64-bit words, an output of `n`
elements, or a launch of the kernel in `blocks` blocks of 64 threads with the buffers `ins` at its
parameters and `out` after them. -/
inductive Cmd where
  | words (name : String) (ws : Array UInt64)
  | output (name : String) (n : ℕ)
  | run (blocks : ℕ) (out : String) (ins : List String)

/-- The line that the session reads for a command, with `kernel` the name under which the session
loaded the kernel's image. -/
def Cmd.line (kernel : String) : Cmd → String
  | .words b ws => s!"words {b} u64:{",".intercalate (ws.toList.map toString)}"
  | .output b n => s!"output {b} {n}"
  | .run w out ins => s!"run {kernel} {w} {out} {" ".intercalate ins}"

abbrev Store := String → Option (Array UInt64)

def Store.set (s : Store) (b : String) (ws : Array UInt64) : Store :=
  fun b' => if b' = b then some ws else s b'

/-- The launch of a `run` command: the kernel of `chanAffine32` on the buffers `bufs`, with the
output's words `o`, in `blocks` blocks of 64 threads. -/
def launchOf (blocks : ℕ) (bufs : List (Array UInt64)) (o : Array UInt64) : Launch :=
  ⟨ptxChanAffine32Kernel, bufs, o, blocks, 64⟩

def Cmd.exec (s : Store) : Cmd → Option Store
  | .words b ws => some (s.set b ws)
  | .output b n => some (s.set b (#[UInt64.ofNat n] ++ Array.replicate n 0))
  | .run w out ins =>
    if out ∈ ins then none
    else do
      let bufs ← ins.mapM s
      let o ← s out
      let o' ← (launchOf w bufs o).seq
      pure (s.set out o')

/-- The launch of a `run` command from `s` meets the PTX memory model. -/
def Cmd.Meets (s : Store) : Cmd → Prop
  | .run w out ins => ∀ bufs o o', ins.mapM s = some bufs → s out = some o →
      (launchOf w bufs o).seq = some o' → (launchOf w bufs o).Meets o'
  | _ => True

def Cmd.execAll (s : Store) : List Cmd → Option Store
  | [] => some s
  | c :: cs => (c.exec s).bind fun s' => Cmd.execAll s' cs

/-- Every launch of `cs`, from the store that the commands before it leave, meets the PTX memory
model. -/
def Cmd.AllMeet (s : Store) : List Cmd → Prop
  | [] => True
  | c :: cs => c.Meets s ∧ ∀ s', c.exec s = some s' → Cmd.AllMeet s' cs

/-! ### The host program -/

/-- The kernel's buffer of a binary32 array: its length, then each element's bits in the low half
of a word. -/
def buffer32 (xs : Array Float32) : Array UInt64 := #[UInt64.ofNat xs.size] ++ floatWords xs

/-- The parameters of the kernel in order. -/
def params : List String := ["W", "b", "lo", "hi", "m", "n", "s", "t"]

/-- The commands before the launch: the buffers of the arrays `W`, `b`, `lo`, `hi` and of the
words `m`, `n`, `s`, `m s`, and the output of `m s` elements. -/
def setupCmds (W b lo hi : Array Float32) (m n s : UInt64) : List Cmd :=
  [.words "W" (buffer32 W), .words "b" (buffer32 b), .words "lo" (buffer32 lo),
    .words "hi" (buffer32 hi), .words "m" #[m], .words "n" #[n], .words "s" #[s],
    .words "t" #[m * s], .output "out" (m * s).toNat]

/-- The launch of the `run` command of the host program on the unpacked arrays. -/
def hostLaunch (W b lo hi : Array Float32) (m n s : UInt64) : Launch :=
  launchOf (((m * s).toNat + 63) / 64)
    [buffer32 W, buffer32 b, buffer32 lo, buffer32 hi, #[m], #[n], #[s], #[m * s]]
    (#[UInt64.ofNat (m * s).toNat] ++ Array.replicate (m * s).toNat 0)

/-- The commands of a launch on the tensors `W`, `b`, `lo`, `hi`, each packed eight bytes to a word
with its byte count, with `m` rows, `n` columns, and `s` boxes, or `none` when `check32` rejects the
shape or the lengths: the setup of the unpacked arrays, then a launch of `(m s + 63) / 64`
blocks. -/
def hostCmds (W : Array UInt64) (wBytes : UInt64) (b : Array UInt64) (bBytes : UInt64)
    (lo : Array UInt64) (loBytes : UInt64) (hi : Array UInt64) (hiBytes : UInt64)
    (m n s : UInt64) : Option (List Cmd) :=
  if check32 W wBytes b bBytes lo loBytes hi hiBytes m n s then
    some (setupCmds (unpack32 W (m * n)) (unpack32 b m) (unpack32 lo (s * n))
      (unpack32 hi (s * n)) m n s ++ [.run (((m * s).toNat + 63) / 64) "out" params])
  else none

/-! ### The theorem -/

theorem buffer32_eq (xs : Array Float32) :
    buffer32 xs = (LeanExe.Source.Arg.array (floatWords xs)).ptxBuffer := by
  simp [buffer32, LeanExe.Source.Arg.ptxBuffer]

theorem Cmd.execAll_append : ∀ (s : Store) (cs ds : List Cmd),
    Cmd.execAll s (cs ++ ds) = (Cmd.execAll s cs).bind fun s' => Cmd.execAll s' ds
  | s, [], ds => rfl
  | s, c :: cs, ds => by
    simp only [List.cons_append, Cmd.execAll]
    cases c.exec s with
    | none => rfl
    | some s' => exact Cmd.execAll_append s' cs ds

theorem Cmd.allMeet_append : ∀ (s : Store) (cs ds : List Cmd), Cmd.AllMeet s cs →
    (∀ s', Cmd.execAll s cs = some s' → Cmd.AllMeet s' ds) → Cmd.AllMeet s (cs ++ ds)
  | s, [], ds, _, h => h s rfl
  | s, c :: cs, ds, ⟨hc, hcs⟩, h => ⟨hc, fun s' hs' =>
      Cmd.allMeet_append s' cs ds (hcs s' hs') fun s'' h'' =>
        h s'' (by simp [Cmd.execAll, hs', h''])⟩

/-- The store after the setup. -/
def setupStore (st : Store) (W b lo hi : Array Float32) (m n s : UInt64) : Store :=
  ((((((((st.set "W" (buffer32 W)).set "b" (buffer32 b)).set "lo" (buffer32 lo)).set "hi"
    (buffer32 hi)).set "m" #[m]).set "n" #[n]).set "s" #[s]).set "t" #[m * s]).set "out"
    (#[UInt64.ofNat (m * s).toNat] ++ Array.replicate (m * s).toNat 0)

theorem setup_exec (st : Store) (W b lo hi : Array Float32) (m n s : UInt64) :
    Cmd.execAll st (setupCmds W b lo hi m n s) = some (setupStore st W b lo hi m n s) := rfl

theorem setup_allMeet (st : Store) (W b lo hi : Array Float32) (m n s : UInt64) :
    Cmd.AllMeet st (setupCmds W b lo hi m n s) := by
  simp [setupCmds, Cmd.AllMeet, Cmd.Meets, Cmd.exec]

theorem setup_params (st : Store) (W b lo hi : Array Float32) (m n s : UInt64) :
    params.mapM (setupStore st W b lo hi m n s) =
      some [buffer32 W, buffer32 b, buffer32 lo, buffer32 hi, #[m], #[n], #[s], #[m * s]] := by
  simp [params, setupStore, Store.set]

theorem setup_out (st : Store) (W b lo hi : Array Float32) (m n s : UInt64) :
    setupStore st W b lo hi m n s "out" =
      some (#[UInt64.ofNat (m * s).toNat] ++ Array.replicate (m * s).toNat 0) := by
  simp [setupStore, Store.set]

/-- **The host program.**  When `hostCmds` gives commands for the tensors `W`, `b`, `lo`, `hi`,
packed eight bytes to a word with their byte counts, and the dimensions `m`, `n`, `s`, with `W'`,
`b'`, `lo'`, `hi'` their unpacked arrays and `t = m s`: the commands run from any store and leave
an output buffer of `t` followed by the words `r` of `chanAffine32`; every launch of the commands
meets the PTX memory model, and the launch of their `run` command meets it with that output; the
tensors hold `4 m n`, `4 m`, `4 s n`, and `4 s n` bytes; the unpacked arrays hold their elements,
element `j` the binary32 value of bytes `4 j` to `4 j + 3`; the unpacked arrays have the lengths of
the shape, which `unpack32` gives by construction; and `r` meets `Meets`. -/
theorem chanAffine32_host (W : Array UInt64) (wBytes : UInt64) (b : Array UInt64)
    (bBytes : UInt64) (lo : Array UInt64) (loBytes : UInt64) (hi : Array UInt64)
    (hiBytes : UInt64) (m n s : UInt64) (cmds : List Cmd)
    (h : hostCmds W wBytes b bBytes lo loBytes hi hiBytes m n s = some cmds) (st : Store) :
    let W' := unpack32 W (m * n)
    let b' := unpack32 b m
    let lo' := unpack32 lo (s * n)
    let hi' := unpack32 hi (s * n)
    let r := chanAffine32 W' b' lo' hi' m n s (m * s)
    (∃ st', Cmd.execAll st cmds = some st' ∧ st' "out" = some (#[m * s] ++ r)) ∧
      Cmd.AllMeet st cmds ∧ (hostLaunch W' b' lo' hi' m n s).Meets (#[m * s] ++ r) ∧
      wBytes.toNat = 4 * (m.toNat * n.toNat) ∧ bBytes.toNat = 4 * m.toNat ∧
      loBytes.toNat = 4 * (s.toNat * n.toNat) ∧ hiBytes.toNat = 4 * (s.toNat * n.toNat) ∧
      Unpacks W (m.toNat * n.toNat) W' ∧ Unpacks b m.toNat b' ∧
      Unpacks lo (s.toNat * n.toNat) lo' ∧ Unpacks hi (s.toNat * n.toNat) hi' ∧
      Shaped W' b' lo' hi' m.toNat n.toNat s.toNat ∧
      Meets W' b' lo' hi' m.toNat n.toNat s.toNat (m.toNat * s.toNat) r := by
  unfold hostCmds at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hm, hn, hs, hmn, hsn, hms, ewB, ebB, eloB, ehiB, hW, hb, hlo, hhi⟩ :=
      check32_sound hc
    have pmn : (m * n).toNat = m.toNat * n.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    have psn : (s * n).toNat = s.toNat * n.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    have pms : (m * s).toNat = m.toNat * s.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    generalize hW' : unpack32 W (m * n) = W'
    generalize hb' : unpack32 b m = b'
    generalize hlo' : unpack32 lo (s * n) = lo'
    generalize hhi' : unpack32 hi (s * n) = hi'
    have sW : W'.size = m.toNat * n.toNat := by rw [← hW', unpack32_size, pmn]
    have sb : b'.size = m.toNat := by rw [← hb', unpack32_size]
    have slo : lo'.size = s.toNat * n.toNat := by rw [← hlo', unpack32_size, psn]
    have shi : hi'.size = s.toNat * n.toNat := by rw [← hhi', unpack32_size, psn]
    have unpacks : ∀ (xs : Array UInt64) (c bytes : UInt64) (N : ℕ), c.toNat = N →
        bytes.toNat = 4 * N → xs.size % 2 ^ 64 = (bytes.toNat + 7) / 8 →
        Unpacks xs N (unpack32 xs c) := by
      intro xs c bytes N hN hB hx
      subst hN
      refine ⟨unpack32_size xs c, ?_, fun j hj => unpack32_get xs c hj⟩
      have := Nat.mod_le xs.size (2 ^ 64)
      omega
    have fits := chanAffine32_fits W' b' lo' hi' m n s (m * s) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    obtain ⟨hseq, hrace⟩ := chanAffine32_seq W' b' lo' hi' m n s (m * s) (m * s).toNat fits
      (Array.replicate (m * s).toNat 0) (by simp) (((m * s).toNat + 63) / 64) 64 (by norm_num)
      (by norm_num) (by omega) (by omega) (by omega)
    have hbufs : (chanAffine32Args W' b' lo' hi' m n s (m * s)).map
        LeanExe.Source.Arg.ptxBuffer =
        [buffer32 W', buffer32 b', buffer32 lo', buffer32 hi', #[m], #[n], #[s], #[m * s]] := by
      simp [args_eq, buffer32_eq, LeanExe.Source.Arg.ptxBuffer]
    have hL : launchOf (((m * s).toNat + 63) / 64)
        [buffer32 W', buffer32 b', buffer32 lo', buffer32 hi', #[m], #[n], #[s], #[m * s]]
        (#[UInt64.ofNat (m * s).toNat] ++ Array.replicate (m * s).toNat 0) =
        buildLaunch ptxChanAffine32Kernel (chanAffine32Args W' b' lo' hi' m n s (m * s))
          (m * s).toNat (Array.replicate (m * s).toNat 0) (((m * s).toNat + 63) / 64) 64 := by
      simp only [launchOf, buildLaunch, hbufs]
    rw [← hL] at hseq hrace
    have hnot : "out" ∉ params := by decide
    have hrun : (Cmd.run (((m * s).toNat + 63) / 64) "out" params).exec
        (setupStore st W' b' lo' hi' m n s) =
        some ((setupStore st W' b' lo' hi' m n s).set "out"
          (#[UInt64.ofNat (m * s).toNat] ++ chanAffine32 W' b' lo' hi' m n s (m * s))) := by
      simp only [Cmd.exec, hnot, ↓reduceIte, setup_params, setup_out, Option.bind_some, bind,
        pure, hseq]
    refine ⟨?_, ?_, ?_, ewB, ebB, eloB, ehiB, ?_, ?_, ?_, ?_, ⟨sW, sb, slo, shi⟩, ?_⟩
    · refine ⟨(setupStore st W' b' lo' hi' m n s).set "out"
        (#[UInt64.ofNat (m * s).toNat] ++ chanAffine32 W' b' lo' hi' m n s (m * s)), ?_, ?_⟩
      · rw [Cmd.execAll_append, setup_exec, Option.bind_some, Cmd.execAll, hrun]
        rfl
      · simp only [Store.set, ↓reduceIte, UInt64.ofNat_toNat]
    · refine Cmd.allMeet_append _ _ _ (setup_allMeet _ _ _ _ _ _ _ _) fun s' hs' => ?_
      rw [setup_exec, Option.some.injEq] at hs'
      subst hs'
      refine ⟨fun bufs o o' hb' ho hs' => ?_, fun _ _ => trivial⟩
      rw [setup_params, Option.some.injEq] at hb'
      rw [setup_out, Option.some.injEq] at ho
      subst hb' ho
      rw [hseq, Option.some.injEq] at hs'
      subst hs'
      exact Launch.meets _ hseq hrace
    · have hout : #[UInt64.ofNat (m * s).toNat] ++ chanAffine32 W' b' lo' hi' m n s (m * s) =
          #[m * s] ++ chanAffine32 W' b' lo' hi' m n s (m * s) := by
        rw [UInt64.ofNat_toNat]
      rw [← hout]
      exact Launch.meets _ hseq hrace
    · rw [← hW']; exact unpacks W _ _ _ pmn ewB hW
    · rw [← hb']; exact unpacks b _ _ _ rfl ebB hb
    · rw [← hlo']; exact unpacks lo _ _ _ psn eloB hlo
    · rw [← hhi']; exact unpacks hi _ _ _ psn ehiB hhi
    · have := chanAffine32_spec W' b' lo' hi' m n s (m * s)
      rwa [pms] at this
  · cases h

/-- For packed tensors of fewer than `2^64` words, `hostCmds` gives commands exactly when the
shape, the byte counts, and the lengths meet `ShapeFits`. -/
theorem hostCmds_isSome_iff (W : Array UInt64) (wBytes : UInt64) (b : Array UInt64)
    (bBytes : UInt64) (lo : Array UInt64) (loBytes : UInt64) (hi : Array UInt64)
    (hiBytes : UInt64) (m n s : UInt64) (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hlo : lo.size < 2 ^ 64) (hhi : hi.size < 2 ^ 64) :
    (hostCmds W wBytes b bBytes lo loBytes hi hiBytes m n s).isSome ↔
      ShapeFits W wBytes.toNat b bBytes.toNat lo loBytes.toNat hi hiBytes.toNat m.toNat n.toNat
        s.toNat := by
  rw [← check32_iff wBytes bBytes loBytes hiBytes m n s hW hb hlo hhi]
  unfold hostCmds
  split <;> simp_all

#print axioms chanAffine32_fits
#print axioms chanAffine32_seq
#print axioms chanAffine32_host
#print axioms hostCmds_isSome_iff

end Library.Numerics.LinearAlgebra.Interval.Channel32Host
