# Direct x86-64 code from LeanExe

The [compiler](../x86/Compile.lean) takes a LeanExe WebAssembly module
and writes an ELF64 object with two symbols.  `lx_code` holds x86-64
instructions.  `lx_info` describes the functions, memory, globals,
imports, and exports.  A C compiler builds the host and links it with
the object.  The executable runs on Linux without Lean or a Wasm engine.

For a valid module that compiles, the
[ordinary compiler theorem](../x86/DirectX86/Compiler.lean) relates each
call in [Talos](../lakefile.lean) to execution of the emitted bytes in
[Rattle](../x86/lakefile.toml).  The theorem covers results,
traps, ordered host requests, stack exhaustion, and divergence while
the live frames fit the budget.

| Question | Where to start |
| --- | --- |
| How do I run an export? | [Build and call GCD](#try-it) or [embed a module in a C program](#module-interface). |
| How do I run a command? | [Linux commands](#linux-commands) covers the two running sums and binary copy. |
| Which bytes and behaviors does Lean check? | [Ordinary compilation](#supported-wasm-and-verification-scope), [linked files](#what-reaches-the-linked-executable), and [command proofs](#what-the-command-file-proofs-establish). |
| Which proofs include the host? | [The static integer sum](#static-integer-sum) covers the linked C instructions.  [Four fixed-input executables](#static-executables) use Rattle's output and exit routines.  The [general WASI host](#general-wasi-host) must implement the specified callbacks. |
| How do I use a source theorem? | [Export calls](#from-a-source-theorem-to-a-linked-call) and [specialized call proofs](#which-call-proofs-come-with-an-object). |
| How do I reproduce the checks? | [Test targets](#checks), [trusted base](trusted-base.md#x86-direct-x86-64), and [recovery record](direct-x86-handoff.md). |

The optional [register loop comparison](performance/registers.md) checks a second implementation of a counted affine loop at its linked function symbol.  The ordinary path through `lx_call` includes a proof of the precise guest stack budget.

## Try it

The commands below run from the repository root on Linux x86-64
with SSE4.1.  The [x86 Lake workspace](../x86/lakefile.toml) uses
the [repository's Lean toolchain](../lean-toolchain) and pins Rattle.
Only the x86 workspace requires Rattle.  The examples use GNU Make,
a C11 compiler, and GNU binutils.  The [static sum](#static-integer-sum)
uses GCC and checks the linked instructions.  The [test suite](#checks)
also uses Node.js.

```sh
make x86-gcd-proof
./build/x86/gcd/gcd gcd 48 18
```

The call prints `6`.  The target emits `gcd.wasm`, compiles it to
`gcd.o`, links the [driver](../x86/invoke.c), and checks
[Gcd.execution](../x86/DirectX86/GcdFile.lean) against those files.
The proof covers the guest call for every pair of unsigned 64-bit
integers.  The driver parses the arguments and prints the result.

For a module with several exports, `make x86-modules` builds the
examples and runs their tests.  `make x86-invoke` links the driver
with a module selected by `WASM`.

```sh
make x86-modules
make x86-invoke WASM=build/x86/general/calls.wasm X86_OUT=build/x86/calls
./build/x86/calls pick 3 4 7
./build/x86/calls sumSq 3 4
```

The two calls print `674` and `25`.  The driver takes a function name
followed by unsigned decimal or `0x` words, one per argument.  Floating-point
arguments use their IEEE bit patterns.  Each process starts a new instance.
The driver writes all results as unsigned decimal words in source order
and flushes stdout before reporting success.  A failed write,
including a broken pipe, returns status 7 (`LX_RESOURCE`).

## Linux commands

`make x86-commands` builds four executables in `build/x86/commands/`.
The two integer executables share `sum.o`.  The host determines
which parts of the process the file proof covers.

| Executable | Build and check | Scope of the proof |
| --- | --- | --- |
| `sum-static` | `make x86-sum-proof` | [Startup, guest, host instructions, and Linux execution](#static-integer-sum) |
| `sum` | `make x86-sum-proof` | [Integer output and exit request](../x86/DirectX86/SumFile.lean) under the WASI host assumptions |
| `sumfp` | `make x86-sumfp-proof` | [Binary64 output and exit request](../x86/DirectX86/SumFpFile.lean) under the WASI host assumptions |
| `copy` | `make x86-copy-proof` | [Bytes copied and exit request](../x86/DirectX86/CopyFile.lean) under the Linux shim and reply assumptions |

For builds alone, the targets are `x86-sum-static`, `x86-sum`,
`x86-sumfp`, and `x86-copy`.  The [integer running sum](../Demos/RunningSum/README.md)
reads signed decimal integers.  With successful I/O it prints the cumulative
total for each valid line before the next blocking read.

```sh
make x86-sum-proof
printf '12\n-5\n20\n' | ./build/x86/commands/sum-static
```

```text
12
7
27
```

The [binary64 running sum](../Demos/RunningSumFp/README.md) accepts decimal
and hexadecimal floats and prints the shortest round-tripping scientific
notation.  The third line shows the residual after sequential binary64 addition.

```sh
make x86-sumfp
printf '0.1\n0.2\n-0.3\n' | ./build/x86/commands/sumfp
```

```text
1e-1
3.0000000000000004e-1
5.551115123125783e-17
```

Both sums accept a final line without a newline.  With successful I/O,
invalid input stops the command with status 28 after the preceding
replies.  [Binary copy](../Verified/Examples/WasiReadAll.lean) reads
at most 1,000,000 bytes for a successful copy.  Longer input gives
status 1 before any write.

```sh
make x86-copy
printf 'hello\n' | ./build/x86/commands/copy
```

`make x86-command-proofs` checks the four executables.
`make x86-commands-check` adds batch cases, interactive pipes, and
read and write errors.  This target also links each general WASI
command with [test wrappers](../x86/short-io.c) using GNU ld's
`--wrap` option to force short transfers and interruptions.
After the target has run, `node x86/commands.mjs build/x86/commands`
repeats the tests on those binaries.  The [checks](#checks) describe
how to select an emulator.

### Static integer sum

[StaticSum.linux_stdio](../x86/DirectX86/StaticProgram.lean) specifies
stdout and the exit status for the [linked file](../x86/DirectX86/StaticFile.lean).
The theorem covers inputs shorter than 10²⁰ bytes, with at most
9,758,825 bytes per line before LF or EOF.  Under the
[launch conditions](../x86/DirectX86/StaticLoader.lean) and successful,
progressing I/O without signals, every fair run writes the decimal
prefix sums through the last valid line.  It exits with 0 at EOF or
28 at the first invalid line.  `StaticSum.linux_failures` also covers
failed transfers and the output prefix written before failure.

`make x86-sum-static` uses GCC to link the same `sum.o` with a
[freestanding C host](../x86/sum-static.c).  The resulting
`build/x86/commands/sum-static` uses Linux `read`, `write`, and `exit`.
It reserves 65,535 pages of virtual memory for a single instance.  The
guest starts with 16 pages, four globals, and a 16 KiB stack budget.
The static host accepts the running sum's three WASI imports and fixed
iovec layout.  The general WASI executable remains `sum`.

`make x86-sum-proof` also checks the
[static ELF](../x86/DirectX86/StaticFile.lean).  `StaticSum.file_layout`
checks the guest bytes, entry pointer, host instructions, initialized
words, and zero-fill range against its load segments.  The checked build
used GCC 13.3.0 and GNU ld 2.42 for x86-64 Linux on Ubuntu 24.04.
A compiler or linker change that alters those instructions or addresses
requires a new proof.  From the [loader and CPU assumptions](../x86/DirectX86/ElfLoad.lean),
`Launch.toGuest` follows the linked startup instructions and
[`Launch.ready`](../x86/DirectX86/StaticReady.lean) establishes the
initial Talos store and guest ABI at entry 23.  After a return to the
saved address, [the exit rule](../x86/DirectX86/StaticExit.lean) reaches
the Linux exit instruction with the saved process status for return
code 256, zero for success, and 126 for other faults.

[The loader check](../x86/DirectX86/StaticLoader.lean) evaluates
Rattle's ELF parser on the same file.  For any valid process ID and
loader random bits, `StaticSum.startup` gives the initial thread,
entry registers, segment mappings, and stack words on Rattle's Zen 4
model.  The [modeled invocation](../x86/DirectX86/ElfHost.lean) sets
both the executable path and the sole argument to `sum-static` and
uses an empty environment.  With an 8 MiB stack limit the loader guarantees 126,686 bytes
below the initial RSP.  [The launch proof](../x86/DirectX86/StaticLaunch.lean)
establishes a mapping for all 16,384 bytes of guest budget plus 16
bytes for startup and 8 for the guest return address.

### Syscalls and scheduling

The [dispatcher proof](../x86/DirectX86/StaticDispatch.lean) follows
the fixed host instructions through argument and memory checks, each
syscall attempt, and the return to the guest.  The
[OS model](../x86/DirectX86/Syscall.lean) supplies syscall replies,
preserves the direction flag, and allows changes to RAX, RCX, R11, and
the other flags.  A read writes its returned bytes to the destination.
Each retry requires another instruction fetch.  The
[stream assumptions](../x86/DirectX86/Streams.lean) require the next
input prefix, EOF only at the end, and successful writes.  A zero
write must decrease a natural-number rank.  A
[schedule](../x86/DirectX86/Schedule.lean) can choose short counts and
any finite number of interruptions from the preceding trace.

[InputBounds](../Demos/RunningSum/Model.lean) requires line lengths
and the decimal digit counts of the running totals to be less than
2⁶⁴ − 3.  [InputLimits](../Demos/RunningSum/Limits.lean) bounds the
length of each line through the first invalid one by `L` and the
digits of each preceding total by `D`.  The [memory bound](../Demos/RunningSum/Correct.lean)
is `4104 + 220 * (L + D) + 1010000 ≤ 65536 * 65535` bytes.
The [stream specification](../Demos/RunningSum/StreamCorrect.lean)
defines the output as one decimal total and newline per valid line
before the first rejection.

[Each instruction cycle](../x86/DirectX86/MachineCycle.lean) uses
Rattle's fetch, decode, and dispatch rules.  [At kernel entry](../x86/DirectX86/SystemCycle.lean),
RCX holds the address after SYSCALL.  The proof checks the number and
arguments of each read, write, and exit in the kernel registers.
The buffers end at or below Linux's `taskSize`.  On return from the
kernel the machine resumes with the saved vector state.  For an
instruction that saved partial progress, Rattle checks privileged
registers at retirement against the most recent save.
[After an interruption](../x86/DirectX86/CycleRun.lean), the next
syscall must retry the same operation with the same pointer.

For a run without signals, [the Linux loader](../x86/DirectX86/KernelBoot.lean)
starts one thread with descriptors 0, 1, and 2.  The
[external world](../x86/DirectX86/StreamWorld.lean) offers a reply
to a read on descriptor 0 or a write on descriptor 1 or 2 with a
matching count.  [The read proof](../x86/DirectX86/ReadBuffer.lean)
checks the kernel's temporary signal record and writes the supplied
bytes to the requested buffer.  [The write proof](../x86/DirectX86/WriteBuffer.lean)
relates the kernel's buffer contents to the request.  At
[exit](../x86/DirectX86/LinuxExit.lean) the last thread releases its
locks and Linux takes the low eight bits of the status.

### Stack, input bounds, and termination

[The stack check](../x86/DirectX86/DepthLimit.lean) gives an upper
bound of 12,560 bytes on the sum of live guest charges.  It reads
the charge from each linked entry, estimates the peak at each
function in definition order, and then checks every call against the
caller's remaining allowance using the completed table.  The check
excludes exception handlers.  If an import throws, [the unwinding
proof](../x86/DirectX86/DepthStep.lean) shows that each subsequent
step preserves the charge until the uncaught exception traps.
[The file theorem](../x86/DirectX86/StaticProgram.lean)
`StaticSum.linux` takes the loader choices, a valid process ID, and
the OS and input hypotheses of the stream proof.  It constructs the
loaded state and proves that each execution produces the specified
standard output bytes and reaches kernel entry for the Linux exit
syscall with the specified status.  The proof derives the input copies,
local initialization, and result transfers from the emitted code.

`StaticSum.linux_total` follows the same file through Rattle's Linux
kernel and scheduler.  The external world supplies the input and
two functions of the preceding trace.  Each function gives the
number of extra bytes that a read or write may transfer after its
first byte.  The count also respects the requested size, the kernel
limit, and, for reads, the remaining input.  This world delivers
no signals.  The preceding `linux` theorem allows interrupted calls
at the syscall boundary.

[The size proof](../x86/DirectX86/StaticBounds.lean) discharges the
input and memory hypotheses of `linux_total`.  `StaticSum.linux_bytes`
covers every input of at most 9,758,825 bytes.  `StaticSum.linux_lines`
uses the [per-line limit](#static-integer-sum) instead.  A sum of at most 10²⁰
integers with at most L decimal digits each has at most L + 20 digits.
This bound applies to every valid prefix, including one followed by a
malformed line.

[StaticSum.linux_stdio](../x86/DirectX86/StaticProgram.lean) fixes the
integers and exit status from the input before quantifying over loader
choices and transfer sizes.  The [uniqueness proof](../Demos/RunningSum/StreamCorrect.lean)
identifies the same integers and status for every such choice.  For
each schedule there exists a fair run, and every fair run terminates
with the same standard output bytes and status.

`StaticSum.linux_failures` allows the system to replace any read or
write in this schedule with a Linux error other than `EINTR`.  On
error, the [stream proof](../x86/DirectX86/StaticErrors.lean) identifies
the last failed request and reply.  Standard output is a byte prefix
of the specified output and may end inside a line.  The static
executable exits with 51 for `ENOSPC` and 29 for other errors.
The command tests give the process a directory as stdin and
`/dev/full` as stdout in separate runs.  The general host maps
the directory error to 31.

For any conclusive Talos result, `StaticSum.linux_outcome` relates
the complete trace to the Linux execution with the same system of
replies and no signals.  It distinguishes normal return, accepted
`proc_exit`, and a trap that makes the host exit with 126.
[The guest result](../x86/DirectX86/StaticResult.lean) excludes
interpreter fuel exhaustion.

The [instruction proof](../x86/DirectX86/FairCycle.lean) allows a
delayed fault to preserve the current step.  A suspension that sets
the resume flag enters a new step requiring that flag.  Interrupts
preserve it.  [The scheduler proof](../x86/DirectX86/FairPlan.lean)
uses Rattle's adequacy theorem to derive `X86.User.Total`.  All reachable
states stay within the model.  Each terminal state has the specified
standard output and exit status, and every fair run terminates.
[The run proof](../x86/DirectX86/RunTrace.lean) gives a fair run
through any reachable state and a terminal visit at or after that
state.

[The source result](../x86/DirectX86/StaticRun.lean) fixes a single
log of requests and replies for every sufficient Talos fuel value.
[The machine proof](../x86/DirectX86/IoTrace.lean) keeps each request
with its reply, including any interrupted attempts at the syscall
boundary.  In the signal-free Linux model, every terminal trace equals
the source log.  [At every reachable state](../x86/DirectX86/FairRun.lean)
the trace is a prefix of that log.  The returned read bytes form a
prefix of stdin, and the bytes written on descriptor 1 form a prefix
of the specified output.  These prefix results also hold on unfair
runs.

### General WASI host

`make x86-wasi` compiles a Wasm file and links it with the general
[WASI host](../x86/wasi.c).  For example, `make x86-copy` produces
the input for this invocation.

```sh
make x86-wasi WASM=build/x86/commands/copy.wasm X86_OUT=build/x86/copy
printf 'hello\n' | ./build/x86/copy
```

The host invokes `_start` with zero arguments and zero results.
The [guest theorems](#what-the-command-file-proofs-establish) require
the host to implement the specified replies and translate a reported
`proc_exit` into the process status.

Each `--env NAME=VALUE` adds an environment entry.  The option `--dir PATH`
preopens one directory as `.` at descriptor 3.  The guest sees its program
name and the arguments following `--`.  By default the environment is empty
and the guest inherits the standard streams.

The directory grant permits reads and changes.  File operations use Linux
`openat2` with resolution beneath that directory, no symbolic links, and no
mount crossings.  Paths must be UTF-8.  Closing descriptor 3 releases the
grant.  File metadata uses Linux `statx` and reports errno 61 for timestamps
outside the unsigned nanosecond range.

The host checks the module name and signature of each Preview 1 import.
It implements the Linux command subset used in this repository.

| Area | Imports and limits |
| --- | --- |
| Streams and exit | `fd_read`, `fd_write`, `proc_exit`.  Exit codes above 125 map to 1.  A host failure or trap exits with 126. |
| Arguments and environment | `args_sizes_get`, `args_get`, `environ_sizes_get`, `environ_get` |
| Time and random bytes | `clock_time_get` for realtime and monotonic clocks, `random_get` |
| Files | `fd_prestat_get`, `fd_prestat_dir_name`, `path_open`, `fd_close`, `fd_filestat_get`.  Slots 4 through 63 accept read, write, and filestat rights. |

## Module interface

`make x86-compile WASM=input.wasm X86_OUT=build/x86/myapp` writes
`build/x86/myapp.o`.  A caller links the object with
[the C runtime](../x86/native.c).  An executable links one module
and can create multiple independent instances of that module.

[The header](../x86/native.h) defines the System V AMD64 interface.
[The state tests](../x86/state.c) exercise repeated calls and custom
imports.  [The array tests](../x86/arrays.c) allocate through the module
and write a length and elements in linear memory.

1. `lx_init` takes an instance, an optional import callback, and its
   user pointer.  It initializes globals and copies data segments in order.
2. `lx_find` looks up a function by name.  `lx_lookup` accepts a
   length-delimited name and returns any kind of export.  `lx_get_global`
   and `lx_set_global` check the export kind.  Writes require a mutable
   global and retain only the low 32 bits for i32 and f32.
3. `lx_call` takes a buffer of at least `max(params, results)` words.
   A call with zero parameters and zero results can pass `NULL, 0`.
   Arguments start at slot zero.  On success the results replace them.
   Both use source order and raw IEEE bits for floats.
4. `lx_destroy` releases the instance's mapping, globals, and descriptor
   tables.

An import callback receives the instance, a vector of words, and the
import index.  It must respect the signature and the instance's memory
bounds.  It returns zero on success or a nonzero status to unwind the
call.  The [counter example](#state-across-calls) follows a write through
a trap and a second call.

The [runtime status](../x86/native.h) returned by `lx_call` is distinct
from the Linux exit status of a command.  The caller sees the effects
that preceded a trap or a rejected frame charge.  A callback can also
return a status of its own.

| Status | Runtime name | Meaning |
| --- | --- | --- |
| 0 | `LX_OK` | Success |
| 1 | `LX_UNREACHABLE` | Execution of `unreachable` |
| 2 | `LX_BOUNDS` | Out-of-bounds memory access |
| 3 | `LX_DIV_ZERO` | Integer division by zero |
| 4 | `LX_STACK` | The next frame charge exceeds the remaining guest stack budget |
| 5 | `LX_IMPORT` | Missing import callback |
| 6 | `LX_ARGUMENT` | Invalid argument |
| 7 | `LX_RESOURCE` | Host resource failure |

The [frame code](../x86/DirectX86/Frame.lean) passes the instance in
`RDI`, the vector address in `RSI`, and the status in `EAX`.  Generated
functions preserve the callee-saved registers and align the stack for
calls.  The default budget is 1 MiB.  The caller must provide enough
native stack for the budget, host calls, and system overhead.  Traps
unwind charged frames.

The host maps the full linear memory capacity.  The guest can access
only the current pages.  [The access checks](../x86/DirectX86/Memory.lean)
use 64-bit effective ends before any load or store.  Memory growth
returns the previous page count or the i32 failure value.  The call
wrapper saves and restores MXCSR.  The import bridge restores guest
rounding and subnormal handling after each host call, including
reentrant calls.

## Supported Wasm and verification scope

The direct compiler accepts a subset of the
[LeanExe encoding profile](../LeanExe/Encoding/README.md).  It handles
i32, i64, f32, and f64, the profile's 61 scalar numeric operations,
locals, globals, multiple function results, direct calls and recursion,
function imports, structured control, traps, one optional 32-bit memory,
active data segments, and the empty WASI function table.  Blocks, loops,
and conditionals take zero parameters and return at most one value.
The default nesting limit is 4,096.  SIMD, indirect calls, and start
sections fall outside this profile.

Each local occupies one 64-bit slot.  The Wasm decoder also accepts
`v128`, so [the scalar check](../x86/DirectX86/ScalarProfile.lean)
examines types, imports, globals, parameters, results, locals, and
every instruction, including nested bodies after an unconditional
transfer.  [Native.compile_scalar](../x86/DirectX86/ObjectProof.lean)
derives this restriction from successful compilation.  The
[rejection proofs](../x86/DirectX86/ScalarCheck.lean) cover unused
vector locals and signatures, a vector block result, and a vector load
inside a block after `unreachable`.

The [compiler theorem](../x86/DirectX86/Compiler.lean) assumes
`Encoding.Spec.Validity.Module m`, `Encoding.decode src = .ok m`, and
`Native.Object.compileObject src = .ok obj`.  The compiler checks the
stack and labels on reachable paths and can skip the tail after a
transfer.  Module validity is a separate premise.  The native drivers
expect trusted modules and host code.

### Ordinary compilation and installation

[The module pass](../x86/DirectX86/Module.lean) emits all functions and
resolves relative branches and calls. [The linker](../x86/DirectX86/DecodeNative.lean)
checks its fixup targets against instruction starts after patching.
[Object.compileObject_decoded](../x86/DirectX86/ObjectProof.lean) proves
that successful compilation uses the decoded module and that the whole
text passed to the ELF writer partitions into instructions accepted by
Rattle's strict decoder.

[Sim.compiler_correct](../x86/DirectX86/Compiler.lean) proves
[Execution.CompilerCorrect](../x86/DirectX86/ExecutionGoal.lean).
It identifies the compiled image, descriptor, entire object, and
text starting at byte 64.  `Execution.Implements` gives the execution
rule for every function, including imports and private callees.
[Info.compiled](../x86/DirectX86/ObjectProgram.lean) also
recovers the parsed descriptor from an object smaller than 2⁶⁴
bytes.  For a linked executable, `Info.executable` uses preservation
of the two payloads to identify the text and the descriptor at their
file offsets.  [Sim.linked](../x86/DirectX86/LinkedBodies.lean)
gives the execution theorem for the image reconstructed by the file
checker.

[The execution goal](../x86/DirectX86/ExecutionGoal.lean) relates the
Talos call, its ordered host requests, and the native execution from the
installed entry.  [The import proof](../x86/DirectX86/ImportRun.lean)
covers every imported entry of a successfully compiled module.  The
caller supplies typed arguments, an initialized instance, the installed
entry and code, the ABI registers, and mapped stack for the live charges.
The [machine state](../x86/DirectX86/InstanceState.lean) requires CMOV,
SSE, SSE2, and SSE4.1.  The [restart policy](../x86/DirectX86/FrameBudget.lean)
excludes saving new flags before a faulting budget store completes.
An import stub dispatches one request at zero guest stack charge.
The [host conditions](../x86/DirectX86/Response.lean) require a
definition for each import, a relation between host state and machine
memory that survives guest writes outside the host's private region,
and a reply at each admitted call.  The reply can return typed values
or trap.  An admitted call must exclude a Wasm exception.  The
continuation must hold for every permitted reply.
[The reduction to definitions](../x86/DirectX86/Defined.lean) isolates
execution of defined entries in `DefinedCorrect`.  The
[simulation proof](../x86/DirectX86/FromBodies.lean) derives it from
the rules for the code emitted at each definition.

[The source theorem](../x86/DirectX86/SourceValid.lean) proves that
each defined entry is safe in Talos and that every conclusive
`Wasm.run` result has a finite small-step execution with that result.
It assumes module validity, typed arguments, the initial store
invariant, and a resolved host that accepts the initial host state.
It covers the 61 scalar operations, memory access and growth, locals,
globals, control, and recursive and imported calls.  At fuel exhaustion
the proof gives a path at least as long as the fuel.

### Register selection and frame copies

The [source trace](../x86/DirectX86/SourceTrace.lean) records each
entry charge and whether the compiler selected a register expression.
A call inside that expression adds a zero charge.  The enclosing frame
already accounts for the expression's temporary words.  The
[inlining test](../x86/DirectX86/InlineCheck.lean) compiles two
functions that each charge 56 bytes at entry.  The call in the second
function uses 56 bytes in total.

For a successful [register selection](../x86/DirectX86/SelectedValue.lean),
the source module has no imports.  The [interpreter path](../x86/DirectX86/PureCall.lean)
records the nested call depths and the return to the original caller.
[Each inlined activation](../x86/DirectX86/InlineBalance.lean) adds zero
bytes to the live charge.  The source steps can therefore match a
single register computation without host effects.

[The register entry proof](../x86/DirectX86/RegisterStart.lean) follows
the selected function from its installed entry through argument loads,
the expression, the result store, and the return to the caller.
[The byte range](../x86/DirectX86/RegisterSlice.lean) comes from the
successful emitter run.  [The frame proof](../x86/DirectX86/RegisterTravel.lean)
derives the scratch area below the frame pointer from the entry debit
and preserves the saved registers and direction flag.

[The compact frame setup](../x86/DirectX86/CopySetup.lean) loads the
input and output pointers and the word count.  [The result layout](../x86/DirectX86/CopiedWords.lean)
separates the source words from the destination.  Each iteration of
[the copy loop](../x86/DirectX86/CopyLoop.lean) loads a word into RAX
and advances RSI.  Both the copy loop and
[the zeroing loop](../x86/DirectX86/WordLoop.lean) store RAX, advance
RDI, decrement ECX, and branch on the zero flag.  The loops execute
six instructions per copied word and four per zeroed word.
[The frame proof](../x86/DirectX86/BulkFrame.lean) preserves the
untouched suffix of each slot array.  [The entry and return proofs](../x86/DirectX86/BulkBodies.lean)
handle empty ranges without entering a loop and use the frame proof
for each nonempty transfer.

[The separate rules for REP MOVSQ and REP STOSQ](../x86/DirectX86/StringSlots.lean)
cover Rattle's partial executions of a repeated string instruction.
For a batch of disjoint words, Rattle may divide a word into bytes and
reorder the memory requests.  [Each permitted swap](../x86/DirectX86/PartOrder.lean)
preserves memory and the values accumulated by the loads.
[The batch rule](../x86/DirectX86/PartTransfer.lean) derives the resulting
words and preserves the source and the surrounding memory.
[A batch](../x86/DirectX86/StringIteration.lean) can write more
destination words than it counts.  The proof keeps the values of
the counted prefix and allows each later word to change until its turn.
On suspension with no counted word since fetch, the processor sets
the resume flag.  [The restart proof](../x86/DirectX86/StringCycle.lean)
shows that the next suspension from that state must decrease RCX.
Induction on the remaining count gives the
[complete transfer](../x86/DirectX86/StringChain.lean) for a positive
count.  The proof assumes the OS services a delayed page fault at a
mapped address.  The retry uses the saved registers and the memory
at the fault.

### Call outcomes and stack use

[The simulation rule](../x86/DirectX86/StepSimulation.lean) composes
individual steps for a fixed initial state.  Each step either fetches
an instruction or leaves the machine unchanged, emits no host request,
and decreases a natural number.  Induction on that number gives a
fetch after a finite prefix of any infinite execution whose frames
fit the budget.  Separate premises cover rejection at entry and
unwinding after a nested call exceeds the remaining budget.

[Implements.total](../x86/DirectX86/TotalCall.lean) gives the complete
Talos execution and the native outcome at the chosen stack budget.
For a return or trap after `k` small steps, [Start.result](../x86/DirectX86/FuelLimit.lean)
proves that `Wasm.run` gives that result for every fuel value greater
than `k`.  With sufficient stack, the machine returns the values or
trap status with the Talos store and requests.  For an infinite call
whose live charges stay within budget, the machine continues to fetch
instructions and match the same request sequence.  In either case,
an unaffordable entry returns status 4 with the store and requests
preceding the rejection.

[Behavior.steps](../x86/DirectX86/GuestPath.lean) gives an execution
of one thread.  At entry the caller supplies Rattle's plain user
registers and the address space of thread zero.  Each host call must
admit a reply with that thread current.  The proof takes one permitted
answer to each processor request, uses the current translation, and
[drains each buffered store](../x86/DirectX86/UserRequests.lean).
Between host calls it constructs steps of `X86.User.Step` with
`x86Isa`.  A [guest instruction](../x86/DirectX86/GuestSteps.lean)
reaches a commit.  If the first attempt sets RF without advancing,
the second must advance.  Each dispatcher call uses the initial code
address, instance, and stack base.  [Site.Within](../x86/DirectX86/Response.lean)
keeps the stack debit for the suspended frames in the path.

For divergence, `SingleThread.Follows` gives one sequence of user
registers and memory states.  Consecutive states span at least one
instruction commit and at least one source step.  The requests between
them equal the requests on that interval of the source run.  For a
finite call without host requests, `SingleThread.silent` gives a
Rattle path from the entry to the returned state.

Persistent fuel exhaustion characterizes source divergence.
[Start.diverges](../x86/DirectX86/FuelDivergence.lean) uses Talos step
determinism to extend one execution when `Wasm.run` yields
`OutOfFuel` at every fuel value.  [Diverges.budget](../x86/DirectX86/FirstStop.lean)
compares that execution with each stack budget.  If the charges ever
exceed the budget, the first such step determines the exact prefix of
requests and the store at rejection.  A single fuel limit cannot
distinguish a longer finite call from an infinite one.

[Tick.exports](../x86/DirectX86/TickExports.lean) compares two exports
of the [same object](../x86/DirectX86/TickCompile.lean).  Both exhaust
every finite Talos fuel supply.  Each iteration sends the current i64
global to an import and stores its successor modulo 2⁶⁴.  Each
definition charges 32 bytes.  At native budget `b`, the recursive
export makes exactly `⌊b/32⌋` requests before it returns status 4
with the updated global.  The loop returns status 4 before the first
request if `b < 32`.  Otherwise it continues with one live frame.
[The source trace](../x86/DirectX86/TickSource.lean) gives the first
`n` loop requests after `4n + 1` steps for every natural number `n`.
`Tick.Repeats.steps` gives a path through those requests at any budget
of at least 32 bytes.  `Tick.Exhausts.steps` gives the path through
the last reply and return for the exhaustion cases.

[The stack reservation](../x86/DirectX86/ExecutionGoal.lean) covers
the sum of live charges at every source prefix that fits the budget.
The initial return address takes another eight bytes.  A mapping for
the full budget and return address suffices by
[`Reserved.of_budget`](../x86/DirectX86/Resource.lean).  A smaller
mapping suffices when a bound on live charges proves `Reserved`.

[The caller stack](../x86/DirectX86/Callers.lean) relates each suspended
frame to the saved Talos continuation.  The budget at the current
entry plus the outstanding charges equals the initial budget.
[Defined calls](../x86/DirectX86/DefinedStep.lean) either enter the
callee or reject its charge and unwind the stack.  An
[imported call](../x86/DirectX86/ImportedStep.lean) records the source
arguments and store, invokes the dispatcher, and checks the response
before resuming or unwinding.  [The return proof](../x86/DirectX86/ReturnRun.lean)
covers fallthrough and explicit return.

[Simulation.finishAt, exhaustAt, and divergeAt](../x86/DirectX86/ExecutionGoal.lean)
accept an upper bound on the live charges up to the initial budget.
For a rejected call, [StoppedAt](../x86/DirectX86/SourceTrace.lean)
limits the charges through the last successful step.  The next entry
tests its charge against the remaining budget.  Each [callback](../x86/DirectX86/Response.lean)
supplies the debit for the suspended frames.  Adding the debit to the
budget at dispatch recovers the initial budget.  The same addition to
the available stack bytes gives at least the initial stack capacity.
These bounds determine how much stack a callback can use for another
guest call on the same instance.

[Completes.peak](../x86/DirectX86/CallPeak.lean) computes the maximum
live charge along a finite Talos execution.  [Peak.run](../x86/DirectX86/PeakRun.lean)
requires mapped capacity for the smaller of that maximum and the
initial budget.  The call returns or traps at every budget at least
as large as the maximum.  At every lower budget it returns status 4
and the effects through the first rejected entry.
[Implements.direct](../x86/DirectX86/ClosedRun.lean) transfers a
`Wasm.Runs false` assertion for a module without imports to this
native execution.  Its result includes the final store, the returned
values, and a proof that the call makes no host requests.

### From a source theorem to a linked call

[Program.master](../x86/DirectX86/MasterCall.lean) uses an export's
[master theorem](../Verified/Master.lean) for any closed module.
[Lookup by name](../x86/DirectX86/MasterLookup.lean) uses the uniqueness
of all exported names to recover the function index and native entry.
The argument values must match the function signature, and the
initial store must satisfy the ABI and heap requirements.  With enough
stack, the call satisfies the specified relation, preserves the ready
heap and the regions apart from moved arguments, and respects the
allocation bound.  The same statement gives status 4 and the store
at rejection for each smaller stack budget.

[Program.verified](../x86/DirectX86/ProgramCall.lean) takes an export's
`Wasm.Runs false` theorem.  The [GCD example](../x86/DirectX86/GcdModule.lean)
uses [gcd_call](../Library/Numerics/Arithmetic/Gcd/Compiled.lean) for all
pairs of unsigned 64-bit words.  [Gcd.execution](../x86/DirectX86/GcdFile.lean)
identifies the guest text and descriptor in the linked file.  With the
ABI mapping and two vector slots, the call needs exactly 224 bytes of
guest stack plus the return address.  [Gcd.cost_eq](../x86/DirectX86/GcdModule.lean)
uses the entry charge as a lower bound.  The compiler translates
tail recursion into a loop, so the charge also bounds all live frames.
With that budget and mapped capacity, the call returns the greatest
common divisor in slot zero and preserves the store.  At every smaller
budget, [Implements.reject](../x86/DirectX86/TotalCall.lean) gives status
4 with the original store and no host requests.  The rejection needs
only the return address on the guest stack.  For either result,
[ClosedRun](../x86/DirectX86/ProgramCall.lean) gives a path of Rattle
user steps from the initialized entry for thread zero through the return.
The command-line driver parses and prints the words outside the guest proof.

### Function bodies and initialization

[The compiler reduction](../x86/DirectX86/FromBodies.lean) requires
proofs of function entry, execution of straight-line operations, and
result transfer.  [The case split](../x86/DirectX86/BodyCases.lean)
uses the rule for the current instruction, including direct calls,
branches, traps, and explicit and implicit returns.

The [syntax proof](../x86/DirectX86/SyntaxProof.lean) transfers a
test on definition bodies to reachable instructions.  For example,
[Fixed.pure](../x86/DirectX86/FixedProgram.lean) proves the absence
of width conversions in every `Verified.compileWith` output, including
the allocator, entries, and table wrappers.
[Fixed.wasi](../x86/DirectX86/FixedCommand.lean) and
[Fixed.process](../x86/DirectX86/FixedProcess.lean) preserve this
property through `Verified.Wasi.compileCalls` and
`Verified.Wasi.compileProcessWith`.

[Info.Program.invoke](../x86/DirectX86/InfoLinked.lean) starts with a
fresh allocation and a call by export name.  The [descriptor reader](../x86/DirectX86/InfoParse.lean)
consumes the linked `lx_info` bytes.  Its result gives the memory limits,
global words, active segments, function offsets and types, import
names, and exports.  [The lookup proof](../x86/DirectX86/InfoLookup.lean)
compares names as counted UTF-8 bytes and recovers the Talos index,
including for an exported import.

[Initialization](../x86/DirectX86/InfoInstall.lean) writes the six ABI
words and the globals and copies each segment in source order.
Later segments overwrite earlier bytes.  The [memory proof](../x86/DirectX86/InfoMemory.lean)
identifies every byte with Talos's initial store, including the zeros
reserved for future growth.  The caller supplies disjoint writable
storage, a zero-filled heap up to the declared capacity, executable
text, and the arguments, stack, and host conditions of
[Info.Caller](../x86/DirectX86/InfoCall.lean).  The general host
assumes that its allocator, C reader, and call wrapper implement
these operations.

[Frame entry](../x86/DirectX86/FrameOpening.lean) records the saved
registers and return address, the reduced budget, and the memory
available to the function.  [The call rule](../x86/DirectX86/ChildStart.lean)
uses [the emitted call site](../x86/DirectX86/InvokeRange.lean) and the
target and exit labels.  The callee receives the slots reserved for its
arguments and results.  [The return rule](../x86/DirectX86/ChildStatus.lean)
recovers the caller's frame from the callee's reply, including after a
host callback that changes the address mapping.  Zero status resumes
the caller with the results.  A nonzero status reaches the caller's
refund instructions and propagates with the final store.

[The unrolled entry](../x86/DirectX86/DirectLocals.lean) copies argument
words and zeroes the declared locals.  [The short return](../x86/DirectX86/ShortResult.lean)
handles zero or one result.  Starting from a typed operand stack, it
puts the [full result word](../x86/DirectX86/ResultWords.lean) in the
caller's vector, with a zero high half for a 32-bit result.  The host
ABI leaves that half unspecified, so the caller normalizes narrow
import results.

### Integer and floating-point operations

[The integer rule](../x86/DirectX86/IntegerRule.lean) proves all 30 cases
of the integer selector.  [The operand rules](../x86/DirectX86/ScalarRule.lean)
use the type stack at emission to identify the operands and destination.
For [unsigned division and remainder](../x86/DirectX86/DivideRule.lean),
the zero case follows the linked branch to the status 3 handler.
On the other path, [the division proof](../x86/DirectX86/DivideWord.lean)
uses the cleared high word to bound the quotient by the dividend.

[The bitwise rules](../x86/DirectX86/FloatBits.lean) cover the four
reinterpretations and both absolute values.  The [SSE fetch proof](../x86/DirectX86/SseStep.lean)
requires CMOV, SSE, SSE2, and SSE4.1 on every core, the same features
as the compiler's decoder.  Rattle represents each by a separate bit.
The [lane proof](../x86/DirectX86/SseLane.lean) keeps the exception masks,
rounding mode, and subnormal settings fixed while allowing MXCSR to
record exceptions.  [The scalar execution rules](../x86/DirectX86/FloatCalculation.lean)
follow both operands through the XMM registers and return a word for
arithmetic, square root, round-to-nearest, or comparison.  For numeric
results, [the self-comparison](../x86/DirectX86/Canonical.lean) selects
the canonical NaN when the parity flag is set.  The rules require
equality of the resulting word with the source calculation.

[The comparison proof](../x86/DirectX86/FloatRelation.lean) establishes
this equality for `eq`, `lt`, and `le` at both widths.  In the
[ordering argument](../x86/DirectX86/SseOrder.lean), each finite operand
has an integer value in units of the smallest positive subnormal.
Talos assigns infinity the next exponent above the finite range and a
zero fraction.  Its magnitude exceeds every finite magnitude.  A NaN
makes all three comparisons false.

[The arithmetic proof](../x86/DirectX86/FloatArithmetic.lean) covers
addition, subtraction, multiplication, and division at both widths.
[The rounding proof](../x86/DirectX86/SseExponent.lean) relates Rattle's
rounded quotient to the scaled integer that Talos packs.  It covers
subnormal results, a carry into the next exponent, and overflow.
[The result equations](../x86/DirectX86/SseSource.lean) account for
the sign of zero, infinities, and invalid operations.

[The unary rules](../x86/DirectX86/FloatUnary.lean) cover square root
at both widths and rounding to the nearest integer at binary32.
For the [square root](../x86/DirectX86/SseRoot.lean), Rattle adds a low
bit when four times the radicand is a nonsquare.  The proof compares
that numerator with each rounding midpoint and derives Talos's test
against the square of the midpoint.

[The conversion rules](../x86/DirectX86/SseConvertFrame.lean) track
the operand, the result, and the exception flags through the register
transfers.  [Signed i32 to f32](../x86/DirectX86/FloatSigned.lean) uses
the same rounded integer as Talos.  For a [change of float width](../x86/DirectX86/FloatCast.lean),
the machine proof derives [an integer formula](../x86/DirectX86/SseCast.lean)
for the rounded value.  Finite binary32 and binary64 magnitudes use
units of 2⁻¹⁴⁹ and 2⁻¹⁰⁷⁴.  Promotion multiplies the integer magnitude
by 2⁹²⁵.  Demotion rounds once with 925 fractional bits.  Cancelling
the common factor preserves both the quotient and the comparison with
the rounding midpoint.  The proof identifies the canonicalized
Rattle result with the [Talos conversions](https://github.com/jsmorph/talos/blob/2425580bde9971fd45c7c1a19edfdcc7f22bc701/interpreter/Interpreter/Wasm/Float.lean#L133-L143)
for every input bit pattern, including NaNs, signed zeros, and
infinities.

[The unsigned i64 conversion](../x86/DirectX86/FloatUnsigned.lean)
branches on bit 63.  For a set bit, the emitter shifts the input right
one bit and ORs the discarded bit into the low bit.  [The rounding
lemma](../x86/DirectX86/SseHalf.lean) preserves the quotient and
the comparison of the remainder with the midpoint.  [Doubling the
converted value](../x86/DirectX86/SseDouble.lean) gives the bits of a
single rounding of the original integer at either precision.

[Signed saturation](../x86/DirectX86/FloatClamp.lean) uses conditional
moves after truncating f32 to i32.  [Unsigned saturation](../x86/DirectX86/FloatToUnsigned.lean)
handles f32 and f64.  On the interval from 2^63 inclusive to 2^64
exclusive, [the subtraction of 2^63](../x86/DirectX86/SseOffset.lean)
is exact.  The code truncates the difference and sets bit 63.
[The scalar instruction proof](../x86/DirectX86/FloatRule.lean)
covers the emitter's 31 floating-point cases.  `FloatRules.all` uses
`Handles.f32DemoteF64` and `Handles.f64PromoteF32` for the two width
conversions.

### Globals, linear memory, and locals

[The global rules](../x86/DirectX86/GlobalRule.lean) use the declaration
and the store's distinct global identifiers to identify the same slot in
Talos and the native table.  [A write](../x86/DirectX86/GlobalData.lean)
replaces one word and preserves all other globals, the instance header,
and the heap.

[Memory size and growth](../x86/DirectX86/PageRule.lean) return the old
page count, except that growth past capacity returns 0xffffffff and
leaves the instance unchanged.  The [success path](../x86/DirectX86/PageData.lean)
updates the page count in the header.  The heap relation includes the
zero bytes up to capacity, so the newly accessible bytes already have
their Talos values.

The Rattle rules for [loads](../x86/DirectX86/PieceLoad.lean) and
[stores](../x86/DirectX86/PieceStore.lean) cover one to eight bytes at
any alignment.  A [page crossing](../x86/DirectX86/CrossPage.lean)
can trigger two translations in either order and a second pass over
both pages.  A fault on a mapped page uses the restart rule.  For a
[torn access](../x86/DirectX86/PieceOrder.lean), each piece retains its
offset in the operand.  Stable bytes and distinct physical addresses
give the same load value and final memory for every permitted order.

For the three [load](../x86/DirectX86/LoadRule.lean) and three
[store](../x86/DirectX86/StoreRule.lean) instructions,
[the guard](../x86/DirectX86/AccessGuard.lean) compares the exclusive
end with the current byte length.  Both operands have 64 bits.
A larger end reaches the bounds epilogue and returns status 2.
Otherwise the address plus offset fits in 32 bits, even when the
exclusive end equals 2³².  The access uses the heap base from the
instance header and the byte order of Talos memory.

[Local access](../x86/DirectX86/LocalStep.lean) uses the same distinction
between incoming words and operand slots.  The [call proof](../x86/DirectX86/SuspendCall.lean)
splits the source stack at the parameter count and follows the three
instructions through the call to the entry for that index.  The
[continuations](../x86/DirectX86/ResumeCall.lean) recover the saved
locals and operands on success or propagate the error on failure.

### Instruction boundaries and control flow

[Object.compiled_payload](../x86/DirectX86/Artifact.lean) proves that the
decoded instructions occupy exactly the slice starting at offset 64 of
the returned object, up to the length of the generated code. Its layout
lemma also accounts for padding before the descriptor.

[Object.compiled_control](../x86/DirectX86/Artifact.lean) proves that each
function entry in the image begins a Rattle instruction in that slice.
For every recorded fixup, the four final bytes interpreted as a signed
little-endian displacement from the end of the field reach the assigned
label, also an instruction start. The proof partitions the bytes on both
sides of the instruction.  The emission and execution proofs below
relate each branch to its Wasm label.

The [function extent proof](../x86/DirectX86/DefinitionRange.lean)
identifies the first byte and the end offset of every definition.
[Interval.Seen.split](../x86/DirectX86/Exposure.lean) carries the frame's
slot bound and the final label table into successive emissions.  For a
relative branch, `Seen.rel` recovers the opcode in the linked text and
the destination assigned to the label passed to the emitter.

The [frame proof](../x86/DirectX86/FrameRange.lean) shows that the
reservation at entry equals the aligned size computed from the maximum
slot count.  It compares the immediates in the entry and refund code
for both the
[stack](../x86/DirectX86/StackRange.lean) and
[register](../x86/DirectX86/RegisterRange.lean) paths.
[The sequence rules](../x86/DirectX86/ScanStep.lean) track the original
block height separately from the current operand stack.  An
unconditional transfer ends the pass.  For a conditional transfer the
rules identify both the code that jumps and the continuation.

[The displacement proof](../x86/DirectX86/NearMatch.lean) gives a
portable Rattle encoding for each linked direct jump, conditional
branch, and call.  [The branch rule](../x86/DirectX86/BranchRun.lean)
executes the result moves and the jump, including moves between
overlapping slot ranges.  It takes the enclosing label's position and
the mapped frame as premises.  The
[conditional rule](../x86/DirectX86/BranchChoice.lean) reads the low
32 bits of the condition.  Zero skips the moves and the jump.

[The control stack](../x86/DirectX86/Scopes.lean) relates the emitter's
labels and operand heights to Talos frames.  A frame records its
protected operands and continuation.  A loop also records the pass
that starts at its header.  [The execution rules](../x86/DirectX86/ControlStep.lean)
match a Talos step to a sequence of Rattle instructions.  When that
sequence is empty, the size of the remaining program and continuations
plus the number of open frames decreases.

## Specialized call proofs

### Which call proofs come with an object?

The [ordinary compiler theorem](#ordinary-compilation-and-installation)
applies whenever any of the four drivers succeeds on a valid module.
The three specialized drivers require import-free modules and check
additional conditions on every definition.  On success they produce
exactly the ordinary compiler's object.  Each target takes
`WASM=INPUT.wasm` and `X86_OUT=OUTPUT` and writes `OUTPUT.o`.

| Make target | Lean function | Result available to a caller |
| --- | --- | --- |
| `x86-compile` | [`compileObject`](../x86/DirectX86/Object.lean) | [Results, traps, and effects at a chosen budget](#call-outcomes-and-stack-use) for every entry of a valid module |
| `x86-compile-pure` | [`compilePure`](../x86/DirectX86/Coverage.lean) | A word result for each definition recognized as a register or stack expression |
| `x86-compile-verified` | [`compileVerified`](../x86/DirectX86/Verified.lean) | The same kind of result for expressions and for straight-line word code with mutable locals |
| `x86-compile-checked` | [`compileChecked`](../x86/DirectX86/ControlCompiler.lean) | [A continuation rule](#composing-a-checked-call) for successful single-result calls with unchanged store, including supported loops and recursion |

For a fixed Wasm file and object, [`verified_of_pure`](../x86/DirectX86/VerifiedCoverage.lean)
proves that `compilePure` success implies `compileVerified` success.
[`checked_of_verified` and `checked_ordinary`](../x86/DirectX86/ControlCompiler.lean)
give the implications from `compileVerified` to `compileChecked` and from
`compileChecked` to `compileObject`.  The [verification knowledge base](../VKB/entries/x86-specialization/README.md)
includes worked examples.

[Object.compiled_contracts](../x86/DirectX86/Backend.lean) starts from
successful ordinary compilation.  It recovers the decoded module,
compiler image, and ELF descriptor.  It identifies the text at offset
64, proves the instruction boundaries with Rattle's decoder, and
gives the dispatch rule for each import.  With validity of the decoded
module, [Sim.compiler_correct](../x86/DirectX86/Compiler.lean) gives
the execution rule for every entry.

Given the same text at any file position, `Object.compiled_contracts`
also gives a `FunctionContract` for every definition.  It gives the entry
offset, a bound on the extent, the frame rules, and a five-instruction
rejection path when the budget is too small.  For a function that
either expression compiler recognizes, `ImplementsCall` provides the
`RunsRegister` or `RunsLinked` rule, with the number of instructions
through return.  Both rules relate the machine result to `Wasm.run`
for arbitrary argument words under the calling assumptions below.

`x86-compile-verified` requires a specialized call rule for every
definition before writing the object.

```sh
make x86-mutable-sum
make x86-compile-verified WASM=build/x86/mutable-sum/step.wasm X86_OUT=build/x86/checked
cmp build/x86/mutable-sum/step.o build/x86/checked.o
```

[Object.compileVerified_correct](../x86/DirectX86/VerifiedProof.lean)
takes one premise, `Object.compileVerified src = .ok obj`. It gives
ordinary compiler equality, a decoded module with no imports, its
image and descriptor, the exact ELF payload, and an `ImageCall` for
every definition at any installation preserving the text.  Each
call has a low-budget return and a successful execution rule for all
arguments with the ABI resources. For actual files use
`Artifacts.verified_calls` with the file proof and object size
bound. It recovers the entry table and code position and yields
`Calls m o e true`, including unexported functions.

Before linking, [Object.verified_object_calls](../x86/DirectX86/ObjectCalls.lean)
uses the same single premise. It proves that the text fits in the returned
object starting at file offset 64 and gives an `ImageCall` for each
definition on those exact bytes. If the object is already a `Disk`, use
`Object.verified_disk_calls` with `compileVerified src = .ok obj.contents`.
[MutableSum.object_call](../x86/DirectX86/VerifiedFiles.lean) applies
this rule to the generated running sum object. The offset identifies the
bytes to map. Executing them still requires the machine state and ABI
resources in the call rule.

[The compiler](../x86/DirectX86/Verified.lean) first uses the existing
expression proofs. On the general stack path it can also accept an
arbitrary straight-line sequence of i64 parameter reads, writes and
tees, constants, addition, subtraction, multiplication, AND, OR, XOR,
`i64.shl`, `i64.shr_u`, `i64.shr_s`,
`nop` and `drop`.
The straight-line rule covers up to 64 i64 parameters, no extra locals,
and one i64 result.  It checks the individual loads and stores in the
direct frame layout.  The ordinary compiler proof also covers the
[counted loops](../x86/DirectX86/BulkFrame.lean) for larger frames.
The analysis checks stack depth, local indices, slot bounds and instruction
encodings. It compares the argument moves, entire body and result moves
to the corresponding slice of emitted text. A failed check rejects the
module. [Image.verifyCalls_iff](../x86/DirectX86/Verified.lean) states
the exact criterion using function indices. Hiding an unsupported
definition from the export table cannot make the check pass.

[Linear.analyze_ok](../x86/DirectX86/LinearProgram.lean) proves the
analysis sound by induction on the program. The intermediate vector
contains the new parameter values and all live operands. It lets the
proof compose `Flow` for successive instructions on arbitrary scratch
contents. `Linear.validate_ok` uses the final stack height to obtain
`WordFlow`. [The image theorem](../x86/DirectX86/FlowCall.lean)
uses the checked window and the compiler's frame proof to extend this
body theorem through the machine return. No test arguments or expected
answers enter the validation.

The compiled checker accumulates bytes in reverse order and reverses
them once at the end. `Linear.analyze_eq_analyzeTR` proves that this
tail-recursive implementation returns exactly the same optional effect
as the recursive specification, including byte order, stack height,
peak slot count, step count and failure.

[Object.verified_passes](../x86/DirectX86/LinearPass.lean) states the
result with the intermediate compiler states exposed. One successful
compilation supplies a common final builder, entry table, linked image
and object payload for all functions. For a body outside the expression
paths, `LinearPass` identifies the builder after the preceding definitions
and the one after frame entry. Compiling the body appends exactly the
validated bytes, updates the peak slot count and leaves the other
builder fields unchanged. The result check, epilogue and following
definitions lead to the same final builder that supplied the linked
bytes. [Linear.emitted](../x86/DirectX86/LinearFrame.lean) explains why
the local types suffice even when labels and patch positions vary.

[VerifiedFiles](../x86/DirectX86/VerifiedFiles.lean) applies the pass
theorem to the mutable step. Replacing the assignment by `local.tee`,
`drop` and `nop` also gives a 12-instruction body. The
[erasure rules](../x86/DirectX86/LinearErase.lean) account for both
validation success and failure.

Among the [coverage theorems](../x86/DirectX86/VerifiedCoverage.lean),
`Object.verified_of_pure` transfers every success
of the expression-only compiler to `compileVerified` with identical bytes.
For a module with some unsupported functions, use
`Artifacts.checked_calls` after ordinary compilation. It gives the
same call theorem for any definition whose individual check succeeds.

`Image.rejects_unsupported` proves that if a definition falls outside
both expression paths and contains an instruction the linear analyzer
cannot parse, every candidate image fails the module check.
`DetPlus.wrapper_rejected` applies this to the out-of-line call in the
determinant wrapper for every export table.  In particular, making
the wrapper private cannot make the module pass. `DetPlus.needs_nested_proof`
applies the rejection result to the actual Wasm file.
`DetPlus.checked_inner` supplies a complete rule for the callee.

For the narrower expression-only criterion use `x86-compile-pure`.

```sh
make x86-det
make x86-compile-pure WASM=build/x86/det/det.wasm X86_OUT=build/x86/checked
cmp build/x86/det/det.o build/x86/checked.o
```

[Object.compilePure_iff and compilePure_correct](../x86/DirectX86/Backend.lean)
prove that the mode accepts exactly successful ordinary compilations
with no imports and [automatic coverage](../x86/DirectX86/Coverage.lean)
of every defined function. The output object is byte-for-byte identical
to ordinary compilation. The coverage check includes unexported functions.
The extra check supplies a word result for each input without requiring
a separate proof of the source invocation.

Run `make x86-pure-check` for [proofs about emitted files](../x86/DirectX86/PureFiles.lean).
`Madd.certified_object` uses the register path and `Det.certified_object`
uses the stack path. `DetPlus.needs_composition` proves the automatic
mode declines the out-of-line wrapper. Its [separate proof](#a-value-live-across-a-native-call)
composes the proofs for the inner and outer functions.

### Which native control transfers are proved?

The [general simulation](../x86/DirectX86/Compiler.lean) follows
branches, calls, and returns in both code generators.  Two earlier
proofs for structured code provide more specific conclusions about
the register expression and the locations of control transfers.

* [Structured.lower_ok](../x86/DirectX86/SymbolicRun.lean) proves that
  successful symbolic lowering preserves the result and store for every
  input and every host environment. It tracks the operand stack, parameters
  and mutable locals. A branch that exits a block carries the declared
  results. A restart carries loop parameters. A nested call gets a fresh
  frame and leaves operands below its arguments intact. Runtime predicates
  require successful translation of both arms. The emitted register tree
  implements a finite computation. This proof reaches the installed
  executable through `lowerFunction_run`, `selected_run` and the usual
  register call rule.
* [Artifacts.path_calls](../x86/DirectX86/ControlObject.lean) works with
  the ordinary object compiler.  It recovers the entry table from the
  object and the code position from the linked executable. Supply the
  decomposition of a function body into a region and a result expression.
  [Dynamic.validate](../x86/DirectX86/ControlObject.lean) recovers the
  slot count and the actual interval between the argument and result
  copies. It validates the copies, region, result expression and extent.
  The theorem yields a `PathCall` on that executable. It handles the
  budget rejection and, given a successful source invocation with
  sufficient budget and a mapped frame, execution through the return.
  [Copy.invokePath](../x86/DirectX86/ControlFrame.lean) proves the frame
  transitions, saved registers, result write and restoration of the
  budget. An application can continue the execution with `Path.bind`.

The [region checker](../x86/DirectX86/ControlRegion.lean) accepts
stack-balanced sequences, [if/else](../x86/DirectX86/ControlChoice.lean)
and [loops](../x86/DirectX86/ControlWhile.lean). Both arms and loop updates
can contain further regions. A [guard](../x86/DirectX86/ControlCondition.lean)
can test a word with `i64.eqz` or compare two words with `i64.eq`, `i64.ne`,
`i64.lt_u`, `i64.le_u`, `i64.ge_u`, `i64.lt_s` or `i64.le_s`.
The [comparison proof](../x86/DirectX86/ControlRelation.lean) relates
the SETcc instruction to the source predicate, including signed overflow.
A loop exits with `br_if 1`, executes its update on the other path and
jumps back with `br 0`. Guards and updates may write both parameters
and locals. The route checker covers one i64 result and up to 64 i64
parameters and locals in total.

A comparison can also produce a word for later arithmetic or a call.
[Condition.widen](../x86/DirectX86/ControlChunk.lean) checks the comparison
and the following `i64.extend_i32_u` at the current stack height. The
[conversion rules](../x86/DirectX86/ControlWiden.lean) cover the same
extension immediately after `i32.const` and `i32.wrap_i64`. Each rule proves
both the Wasm transition and execution at the corresponding machine
addresses. The load and store emitted for the extension must refer to
the result slot even when the result already has its upper half clear.
The enclosing function still takes and returns i64 words.

A [bottom-tested loop](../x86/DirectX86/ControlRepeat.lean) can instead
end with a comparison and `br_if 0`. It executes its body before the
first test. The body may contain balanced regions and calls. The
[native loop proof](../x86/DirectX86/ControlRepeatPath.lean) reestablishes
the loop invariant on the taken back edge and resumes after the jump
on the untaken edge. The proof uses source fuel to justify induction.
The native code has no fixed trip limit.

For a function with three arguments and two locals, the caller supplies
three words. The callee copies them to slots 0 through 2, initializes
slots 3 and 4 to zero, and uses slot 5 for the first operand and the
result. [Active.zero](../x86/DirectX86/ControlInitialize.lean) checks each
zeroing instruction in the installed code and proves its effect on arbitrary
scratch words. [Flat.Uniform](../x86/DirectX86/ControlFlat.lean) relates
execution with separate parameter and local lists to execution in a single
indexed frame. [packed_run](../x86/DirectX86/ControlPacked.lean) applies
that relation to the initial state and preserves the caller’s operand
suffix. [Delivers.packed](../x86/DirectX86/ControlOutcome.lean) combines
these facts with the path proof. An explicit return jumps to the same
result copy used by fallthrough.

The [route checker](../x86/DirectX86/ControlRoute.lean) also accepts a
value-producing `if (result i64)`. Each fallthrough arm leaves one word. Either
arm can contain calls, balanced regions and a further result conditional.
The [join rule](../x86/DirectX86/ControlCond.lean) preserves the word from
the selected arm and proves the jump over the other arm. The caller
reserves space for potential callees on both paths. A conditional used as
a statement still requires each arm to leave an empty stack.

A [result block](../x86/DirectX86/ControlScope.lean) can also enclose
a value-producing expression. After producing the word, an arm may use
[an explicit jump](../x86/DirectX86/ControlExit.lean) to return or to
branch to any enclosing result label. For example, inside two nested
result conditionals within a result block, branch depths 0 and 1 select
the inner and outer joins, 2 selects the block end, and 3 returns from
the function. The checker first computes the end offsets. It then checks
every branch displacement against the [stack of label addresses](../x86/DirectX86/ControlReply.lean).
The [exit join](../x86/DirectX86/ControlExitJoin.lean) proves that only
fallthrough needs the jump over the other arm. The callee list excludes
unreachable instructions after an unconditional transfer.

The [continuation rule](../x86/DirectX86/ControlResume.lean) starts
a sequence of arithmetic, local operations and direct calls with the
word from a block or conditional already on the stack. The sequence must
finish with one word. A branch to the local join executes that sequence.
A return or jump to an outer label bypasses it. The checker accounts for
all potential calls in the suffix when deriving the stack reservation.

An [empty-result block](../x86/DirectX86/ControlGuarded.lean) may
wrap a balanced region. It may also start with a word comparison and
an immediate `br_if 0`. The [native path](../x86/DirectX86/ControlGuardPath.lean)
either jumps over the rest of the block or executes it. The guard and
the remaining region may both make calls. The route still requires an
empty operand stack on entry to these regions. Branches that must
discard older operands before an explicit return or result-label transfer
use the [result move](../x86/DirectX86/ControlCarry.lean). The checker
computes the operand height after the last call or expression. For one
word no copy is needed. Otherwise it verifies the load of the top word
and store to the first operand slot before checking the jump. The source
keeps the older values until the destination consumes its result.
For conditional transfers across multiple labels, the general
simulation uses the [branch rule](../x86/DirectX86/BranchChoice.lean).

### Compiling a checked native loop

Run these commands from the repository root on x86-64 Linux.

```sh
make x86-mul-loop-proof
build/x86/mul-loop/mul mulLoop 1000000 7 9
make x86-compile-checked WASM=build/x86/mul-loop/mul.wasm X86_OUT=build/x86/checked
cmp build/x86/mul-loop/mul.o build/x86/checked.o
```

The call prints `7000009`.  The comparison checks byte equality of the
ordinary and checked objects.  The [source proof](../x86/DirectX86/MulLoop.lean)
uses induction on execution fuel to show that after `n` iterations
the result is `acc + n*x` modulo 2⁶⁴. The [file theorem](../x86/DirectX86/MulLoopFile.lean)
`MulLoop.correct` covers every triple of 64-bit arguments. It proves
decoding, equality of the ordinary and checked compiler results to the
object on disk, preservation of the linked sections, the low-budget
rejection rule and a path to the continuation at the return address.
The machine hypotheses include mapped caller and frame cells,
restart policy, budget and argument capacity. The proof starts at the
exported native function. The C command-line parser and printer are
outside the theorem.

[Object.compileChecked_correct](../x86/DirectX86/ControlCompiler.lean)
requires only compiler success to derive the payload and execution rule
for every definition. A client supplies the placement of the payload
in executable memory. For linked artifacts, use
`Artifacts.checked_executions` with section preservation and a file size
bound. For leaf functions the [execution rule](../x86/DirectX86/ControlExecution.lean)
takes a successful source word result with unchanged store and the
machine hypotheses. For the stack strategy, `Execution.stack` removes
the temporary-space obligation. Compose the resulting path with the
caller's continuation using `Path.bind`.

The driver first tries the total call checker. The theorem
`Object.checked_of_verified` guarantees identical output on every
success of `compileVerified`. The [choice of fallback](../x86/DirectX86/ControlChecked.lean)
uses the signature, local types and top-level instructions. It sends
mixed signatures and mixed local types to the typed stack checker below.
For word code the fallback [parser](../x86/DirectX86/ControlParse.lean)
recovers the region and suffix from the Wasm instructions. Its search
depth is 64, independent of the number of runtime loop iterations.
The [image checker](../x86/DirectX86/ControlChecked.lean) checks the
corresponding native intervals and jumps. Imports and any function
without a supported proof make this driver reject the module. The
ordinary compiler accepts a wider profile.

### Composing a checked call

For a uniform statement over all checked functions, start with
[Object.compileChecked_implements](../x86/DirectX86/ControlSimulation.lean).
The only premise is a successful checked compilation of the supplied
Wasm bytes. The theorem identifies the ordinary compiler output, decoded
module, image, descriptor and ELF payload. Once the payload is installed,
every defined function, including each private callee, satisfies
[Implements](../x86/DirectX86/ControlStorage.lean).

On linked files, use `Artifacts.checked_implements` with the successful
compilation, section-preservation proof and file-size bound. To continue
a proof after the call, apply `Implements.then_run` for word calls or
`Implements.then_scalar` for typed scalar calls. The caller supplies
a Wasm execution returning one value without changing the store, the
mapped entry and ABI state, non-overlap and address bounds, restart policy
and sufficient budget. [Storage.ready](../x86/DirectX86/ControlStorage.lean)
describes the remaining memory requirement.

| Lowering | Additional resources |
| --- | --- |
| Typed scalar body | The mapped frame alone, with its base as the low address |
| Leaf or inlined expression | Temporary slots used by the register code, if any |
| One direct stack child | The child's frame and combined budget |
| Multiple or structured calls | Mapped descendants reachable from the call sites |
| A recursive path | The same reservation down to the source fuel used in the proof |

The [case analysis](../x86/DirectX86/ControlImplements.lean) derives the
callee behavior from compiler checks. For recursive paths, instantiating
the depth bound at the supplied source fuel suffices. The continuation
receives [Copy.Success](../x86/DirectX86/StackCall.lean), including the
saved return address, restored budget, zero status, preserved caller
memory and returned word in vector slot zero. The entry-budget rejection
rule holds independently of the source result.

The uniform rule takes a successful source execution.  For traps
and divergence, [Implements.total](../x86/DirectX86/TotalCall.lean)
classifies the behavior of an ordinary compiled call.

### Mixed scalar signatures

[Typed.inspect](../x86/DirectX86/TypedCall.lean) checks functions with a
single scalar result and up to 64 parameters and locals combined.
The checked frame may contain i32, i64, f32 and f64 values.
[Initialization](../x86/DirectX86/TypedInit.lean) checks each zero store
and proves that its bits represent the declared local's initial value.
The argument count locates the start of the initializers. The combined
count locates the return slot.
[Typed.params](../x86/DirectX86/TypedStack.lean) reads narrow arguments from
the low 32 bits. [Span.get](../x86/DirectX86/TypedRead.lean) checks the
32-bit register move that clears the upper half. Every narrow operand
and result then has a zero upper half. Float reads, constants and copies
preserve the IEEE bit pattern, including signed zero and NaN payloads.

The [instruction checker](../x86/DirectX86/TypedCheck.lean) accepts scalar
constants, parameter reads and writes, tee, drop, nop, wrapping an i64
to i32, unsigned extension of i32, word arithmetic, shifts and comparisons.
It also covers all the i32 integer operations in the encoding profile.
[Addition and AND](../x86/DirectX86/TypedNarrow.lean) update EAX.
[Zero and binary comparisons](../x86/DirectX86/TypedCompare.lean) use
the full words after the proof establishes that both high halves are zero.
[Signed byte extension](../x86/DirectX86/TypedSign.lean) returns
`4294967295` on input `255`. This path is also available when both the
parameters and result are i64 and the body uses i32 arithmetic.
[Reinterpretation](../x86/DirectX86/TypedBits.lean) in both directions
retains each bit. [Absolute value](../x86/DirectX86/TypedAbs.lean)
clears the sign bit with AND for f32 or BTR for f64. Both proofs include
infinities, signed zeros and every NaN payload. The arithmetic SSE
instructions remain outside
this rule. The [span proof](../x86/DirectX86/TypedSpan.lean) composes the
type stack, PC, slot contents and memory changes of successive instructions.

[Nested control](../x86/DirectX86/TypedScope.lean) covers blocks, either
arm of an `if`, and loops that fall through. The checker follows both
the conditional displacement and the jump over the alternative. Each
arm preserves the older operands and leaves the declared result types.
For example, an i32 already on the stack can be added to the result of
an `if` after the join. This rule permits local assignments within an arm.
The [typed loop checker](#mixed-loops-and-calls) also handles nested
transfers and restarts through its stack of labels.

[Typed.chunk](../x86/DirectX86/TypedChunk.lean) connects those rules
to straight-line sequences that temporarily use narrower or floating
values. The checker recovers the i64 locals and every live i64 operand
at the end of the sequence. An i64 function can thus narrow and compute
with i32 before calling another function, continue after the return and
use the same operations in a loop or a recursive path. These boundaries
still require i64. [Fits.arguments](../x86/DirectX86/TypedArgs.lean)
proves the stack split for arbitrary scalar argument types independently
of the call selector.

[Typed.Body.run](../x86/DirectX86/TypedBody.lean) evaluates a checked body
for arbitrary argument and scratch words. Source fuel must exceed the
maximum nesting depth of the checked body. Its source equation preserves
an arbitrary suffix of older operands. [Typed.Checked.call](../x86/DirectX86/TypedCall.lean)
proves the returned bits agree with this value for every permitted frame
and includes the budget rejection rule.

Run `make x86-mixed-sum-proof` to build the Wasm file, compare both object
outputs, link the program and check [MixedSum.correct](../x86/DirectX86/MixedSumFile.lean).
For example, `build/x86/mixed-sum/sum sum32 4294967295 1` prints `0`.
For every pair of argument words, the low 32 bits of their sum are the
source result. The linked call returns that result zero-extended in the
first vector slot. The proof includes exact decoding and object equality,
the code location in the executable, budget rejection, and a continuation
after the machine return under the mapped-frame and budget assumptions.
The C argument parser and decimal printer are outside the theorem.

For a conditional with a value already on the stack, run
`make x86-max-plus-proof`. The command
`build/x86/max-plus/sum maxPlus 3 2 9` prints `12`.
[MaxPlus.eval](../x86/DirectX86/MaxPlus.lean) proves that the source
returns `base + max(x, y)` modulo 2³². All three arguments use their low
32 bits. The function saves `x` in a local, compares it with `y`, then
adds the selected value to the base after the join.

[MaxPlus.correct](../x86/DirectX86/MaxPlusFile.lean) and
[MixedSum.correct](../x86/DirectX86/MixedSumFile.lean) instantiate
[ScalarExport](../x86/DirectX86/TypedArtifact.lean). This rule combines
the source equation with the exact checked object and the linked
instructions of a single-entry image. It quantifies over the caller's
postcondition so the proof can continue at the return address.

### Mixed calls across stack frames

[Typed.recover](../x86/DirectX86/TypedCompose.lean) checks the operand
types and the destination and status branch at each native call. For
example, a call taking i32 and i64 and returning i32 leaves a live
operand below the arguments untouched. [Chain.call](../x86/DirectX86/TypedChain.lean)
replaces those two arguments by one i32. The caller may pass this
result to a second call before consuming the older operand.

[Typed.rounds_ok](../x86/DirectX86/TypedGraph.lean) proves the dependency
check by induction on rounds. Both forward and backward references work.
Each callee must have a proof in an earlier round. A cycle cannot justify
itself. [Chain.branch](../x86/DirectX86/TypedBranch.lean) checks the call
requirements of both arms, including those inside nested blocks. At the
join both arms must agree on the types and preserve the enclosing stack.
The machine proof follows the selected arm and its jump to the join.
Mixed loops and recursive calls use the fuel-indexed rules below.

[Composed.nested](../x86/DirectX86/TypedNested.lean) lifts this reasoning
through the entire frame. At a linked entry, apply
[Implements.then_typed](../x86/DirectX86/ControlSimulation.lean) with a
successful source run and the reservation for descendant frames. The
continuation receives the exact bits of the source result after RET.

### Mixed loops and calls

The [typed loop checker](../x86/DirectX86/TypedLoopCheck.lean) uses
[passageAt](../x86/DirectX86/TypedPass.lean) to follow nested blocks,
loops, and both arms of an `if`.  Each label records the operand types
below it and the values that a branch carries.  An unconditional
transfer ends the current sequence.  For `br_if`, the checker requires
both the taken move and a jump past it on the untaken path.

[Passage.loopRun](../x86/DirectX86/TypedBack.lean) uses source fuel to
follow restarts.  [Landing.finish](../x86/DirectX86/TypedExit.lean)
identifies the returned value for fallthrough, a branch to the function
label, and an explicit return.  [Typed.loops_ok](../x86/DirectX86/TypedLoop.lean)
lifts a successful source invocation into a linked execution under the
frame and reservation assumptions.  [Outward.returned](../x86/DirectX86/Outward.lean)
applies the rule to a nested branch after a mixed-signature call.
For inputs `a : i32` and `b : i64`, the function returns 73 for zero
`a` and the low 32 bits of `a + b` otherwise.

The [post-test loop](../x86/DirectX86/TypedRepeat.lean) and
[pre-test loop](../x86/DirectX86/TypedWhile.lean) remain checked examples
of the two fixed shapes.

### Recursive calls with mixed arguments

For a typed call that can reach a cycle or a loop in another function,
[the checker](../x86/DirectX86/TypedCycle.lean) computes a candidate
set of functions and checks that it is closed under calls. Every retained
function must have a checked frame and body or a separate total word
proof. Removing a candidate can only help if no retained caller needs it.

[Typed.recursiveCheck_ok](../x86/DirectX86/TypedCycle.lean) proves the
call rule for each depth by induction.  At depth zero a successful source
call cannot enter a child. At positive depth the caller may invoke a
child at the preceding depth. The proof covers argument order, old
operands below the arguments, the native destination, status check,
result type and return to the caller. Recursive calls may appear inside
branches and loop bodies.

[The linked rule](../x86/DirectX86/ControlImplements.lean) instantiates
the depth with the fuel of the successful source execution supplied by
the caller. The reservation must cover that depth. This can overestimate
the actual stack use. It gives no termination guarantee for a cycle.
The [checked cases](../x86/CheckedCases.lean) include a self-call, a
mutually recursive pair and a wrapper calling a loop. The countdown
passes an i32 counter and i64 seed, then adds one after each return.

### A linked export with nested source calls

`make x86-score-proof` builds and checks a [three-function module](../x86/DirectX86/Score.lean).
Run `build/x86/score/score score 8 3` to get 18. The private function
`distance` takes the unsigned absolute difference. Its caller adds one,
keeping a value on the operand stack across the call. The exported
function adds the result to an accumulator three times in a loop.
All arithmetic wraps modulo 2⁶⁴.

[Score.export_rule](../x86/DirectX86/ScoreFile.lean) proves the formula
for every input pair at the linked export. It includes equality with the
ordinary object, the entry offset, budget rejection, the Wasm result and
a native continuation rule under the mapping and budget premises of
[ExportRule](../x86/DirectX86/ExportRule.lean). The command-line parser
and printer are outside this rule. This example uses symbolic inlining
and finite unrolling. For an actual backward jump see `mulLoop`.

The [file proof](../x86/DirectX86/ScoreImage.lean) joins separately
checked decoding, code generation, [instruction boundaries](../x86/DirectX86/ScoreScan.lean),
[patches](../x86/DirectX86/ScoreLinks.lean) and per-function checks.
The boundary table is a proposed witness. Its proof checks the decoder
at every instruction and accounts for all 931 bytes of the text section.

### Checking an out-of-line call

The [call planner](../x86/DirectX86/ControlPlan.lean) handles a single
out-of-line call between two straight-line word sequences. It finds the
call in the source, computes the operand height, recovers the target
from the entry table and checks the actual argument setup, relative
CALL and status branch. The [source rule](../x86/DirectX86/ControlSplice.lean)
preserves every operand below the arguments. The [native rule](../x86/DirectX86/ControlInvoke.lean)
transports the mapped child frame through the caller's stores. It uses
the remaining budget for the child and returns through both frames.

[DetPlus.installed_wrapper](../x86/DirectX86/DetPlusChecked.lean) derives the linked
call via `Artifacts.checked_executions` and `DetPlus.certified_wrapper`.
The proof uses the actual Wasm, object and executable files and does
not depend on the separate hand proof of the native wrapper body.

For these wrappers, `Image.contract` gives
[OutOfLine](../x86/DirectX86/ControlCertified.lean). The rule derives a
source result and a source continuation for every input, and an
execution path to the native continuation. The client must supply both
mapped frames, disjointness, and enough budget for the sum of their
charges. The caller's initial low-budget rejection is included.
The intermediate case where only the outer frame fits still uses
the separate failure proof in [detPlusOne](../x86/DirectX86/DetPlusFile.lean).
This single-call rule requires the callee's total stack proof and a
nonempty argument vector.

### Successive native calls

For multiple calls, a register callee or a child that calls another
function, the [series checker](../x86/DirectX86/ControlSeries.lean)
uses the length of the Wasm body as a search bound. It recovers each
intervening word sequence, checks its bytes and computes the argument
offset at the current operand height. A successful check gives
[ManyCalls](../x86/DirectX86/ControlCallee.lean) through the same
`Artifacts.checked_executions` theorem. The [induction](../x86/DirectX86/ControlSequence.lean)
keeps the source and native operand values in agreement at each call.

The caller supplies mapped space to the lowest address needed by any
callee. Each callee must fit in the remaining budget after the caller
reserves its own frame. The stack area can be reused after a return.
[Subframe.reuse](../x86/DirectX86/Reuse.lean) recovers the permissions
and new contents of the scratch slots without assuming the old values
survived. For register callees the reservation also covers the temporary words
below the frame. A zero-argument callee needs one writable slot for its
result. The caller reserves `max(numParams, 1)` slots at the call site,
while the source pops exactly `numParams` arguments. Older operands survive.
The series checker also handles single calls to zero-argument functions.

The [call graph proof](../x86/DirectX86/ControlGraph.lean) starts with
an empty list of verified targets. Each round can add total leaves and
callers whose targets were proved in a previous round. At most one round
per definition suffices for an acyclic graph, even if callers precede
all their callees in the module. The proof uses no assumed execution
rule for any callee.

For a deep call chain, [Available](../x86/DirectX86/ControlReserve.lean)
specifies the required memory. A reservation identifies the caller's
stack pointer, remaining budget and the callee index. The client
supplies mappings for those reservations, including each deeper call
with its own stack pointer and reduced balance. Each return restores
the previous balance. The graph rule applies to straight-line word
sequences with direct calls.

### Calls inside control flow

[MovingCalls](../x86/DirectX86/ControlMoving.lean) applies to a structured
caller with calls in conditions, either arm of an if, a loop body or its
continuation. [The planner](../x86/DirectX86/ControlRoute.lean) checks both
branch destinations, including paths skipped by a particular invocation.
It lists every possible direct target in `Control.sites`. Supply stack
space and budget for those targets. An iteration can reuse that space
after each return. The [graph proof](../x86/DirectX86/ControlReach.lean) can use this
rule for callees as well as for the exported function. A callee may loop,
call another function during each iteration and return into a caller with
live operands. The proof uses the same fuel as the enclosing source
execution. The caller only resumes when the callee returns. It applies
to acyclic call graphs, with the functions in any definition order.

Run `make x86-loop-call-proof` for [loopCall](../x86/DirectX86/LoopCall.lean).
[LoopCall.correct](../x86/DirectX86/LoopCallFile.lean) gives
`acc + n*x` modulo 2⁶⁴ for arbitrary inputs. The theorem includes the
[exact ordinary object](../x86/DirectX86/LoopCallObject.lean), the
checked object and the continuation after returning from the linked
export. The proof applies `Implements.then_run` with an arbitrary caller
continuation. It requires the mapped caller, the callee reservation and
sufficient budget. It also gives the entry rejection rule.
The target compares the checked and ordinary objects and runs the linked
program. There is a CALL at 0x1a1 and a jump from 0x20b to 0x10c in
the code section. `make x86-checked-cases` also tests calls in a loop
guard and both arms of a nested conditional, including a displacement
change at each site.

### Recursive calls

For functions that reach a cycle, [the recursive checker](../x86/DirectX86/ControlCycle.lean)
checks the bodies first. Its `readyAtDepth` theorem proves the source
and machine rules by induction on interpreter fuel. Each call has
strictly less fuel available. At depth zero an invocation that reaches
a CALL cannot return a successful source result. Thus the rule applies to
both self-recursion and mutual recursion without assuming that a call
terminates. An infinite cycle cannot serve as a total result proof.

For these functions `Image.contract` gives `MovingCalls` for any chosen
finite [depth](../x86/DirectX86/ControlDepth.lean). The bound must cover
the supplied source invocation. Reservations cover potential callees
to that depth, so they can be conservative for programs that take only
one branch or use most of their fuel to run a loop. They require no
further mappings at depth zero. Budget and stack space remain explicit
premises for a successful machine return.

Run `make x86-rec-add-proof` for a self-call with a live operand beneath its
arguments. [RecAdd.run](../x86/DirectX86/RecAddProof.lean) proves the
source result `acc + n*x` modulo 2⁶⁴. Each recursion level consumes
two units of interpreter fuel. The base case uses two more.
[RecAdd.correct](../x86/DirectX86/RecAddFile.lean) connects this formula
to the [actual object](../x86/DirectX86/RecAddObject.lean), checked compiler
output, linked bytes and continuation through the native return. The
caller supplies the stack and budget reservation for depth `2*n + 2`.
The proof applies `Implements.then_run` to that source invocation. The
compiler theorem discharges the recursive call by induction on fuel.

The same file contains `RecAdd.execution` for every related initial
state and budget.  It uses the ordinary compiler equality, the linked
bytes, and [module validity and the body checks](../x86/DirectX86/RecAddValidity.lean).
This proof includes execution up to a failed stack charge.

Run `make x86-double-det-proof` to check the two calls in
[doubleDet](../x86/DirectX86/DoubleDetFile.lean). The proof compares the
ordinary compiler output with the object on disk, including the bytes at
both call sites. `installed_wrapper` supplies the caller rule in the linked
executable. `computed_value` identifies its result for every input as
`1 + (a*d - b*c) + (a*d - b*c)` modulo 2⁶⁴. The target also runs the
executable on positive and wrapping examples.

The [control rules](../x86/DirectX86/ControlRun.lean) can also be used
individually. The [transfer checker](../x86/DirectX86/ControlTransfer.lean)
accounts for the optional move of a word, the condition test and either
sign of the relative displacement. A loop body must reach the invariant
at its real restart target. A [native call window](../x86/DirectX86/ControlCall.lean)
can be discharged with an installed callee rule and the call-site mapping.
[Control.recurse](../x86/DirectX86/ControlRecursion.lean) allows recursive
and mutually recursive proofs by exposing only calls at smaller source
depth.  That rule takes proofs of the bodies, the import interface,
and the validity of the function indices.  The [ordinary compiler
theorem](../x86/DirectX86/Compiler.lean) derives its own body rules
from emission.  It covers calls, memory, globals, floating point,
and traps under the [host and caller assumptions](../x86/DirectX86/ExecutionGoal.lean).

## What reaches the linked executable?

For a module with a file proof, start with
[Artifacts.compile_iff](../x86/DirectX86/DiskTable.lean). Assume that
the object fits in a 64-bit file and that the source, object and
executable satisfy [Artifacts](../x86/DirectX86/ObjectFile.lean).
Under those hypotheses the two checks below are equivalent.

- Ordinary compilation of the source bytes yields exactly the object file.
- Compiling the decoded module yields the text and the entry table
  recovered from that object.

The reverse direction reconstructs the object. The forward direction
uses [elf_injective](../x86/DirectX86/ElfText.lean) to recover both
payloads from the section lengths. Given the same module,
[describe_entries](../x86/DirectX86/Descriptor.lean) shows that equal
descriptor bytes determine all the bounded function offsets. The
reader checks that the offsets are strictly increasing and inside the
text. The [installation proofs](../x86/DirectX86/InstalledContracts.lean)
identify the copies of both payloads at their named symbols in the
executable's file-backed segments.  The loader must map those bytes
as specified.  [The initialization proof](../x86/DirectX86/InfoLinked.lean)
reads the records from the linked bytes and performs the stores
in Rattle's memory model.  The general host's compiled C reader
remains an assumption.

[compile_entries](../x86/DirectX86/EntryTable.lean) identifies the
target of each recorded function displacement with the entry of its
index. For an invocation whose two fixups survive to the final builder,
`indexed_call` combines this result with a decoder hit on the call. It
recovers the callee, the caller's error exit and the check on the
argument setup. This needs evidence of the emitter invocation and of
preservation of the fixups. It does not infer them from a byte scan.

### How to use a verified function in a caller

For a closed module and an existing source theorem, the ordinary
compiler provides [Program.verified and Program.master](#from-a-source-theorem-to-a-linked-call).
For a word function accepted by `compileVerified`,
[Artifacts.verified_export](../x86/DirectX86/ExportRule.lean) also
supplies an instruction count and a continuation rule.  Choose a
type of application inputs, a function `pack` from inputs to argument
words, and the mathematical answer. Supply the file proof,
object size bound, successful verified compilation, export and function
lookups, and the Wasm result for each input. For example, the
[mutable step](../x86/DirectX86/VerifiedFiles.lean) uses this rule.

```lean
theorem MutableSum.export_rule :
    ExportRule MutableSum.wasm MutableSum.source MutableSum.obj MutableSum.exe "step" MutableSum.fn
      (fun x : UInt64 × UInt64 => pairWords x.1 x.2) (fun x => x.1 + x.2) :=
  MutableSum.files.verified_export (i := 0) (by decide +kernel) MutableSum.certified rfl rfl
    (fun x => MutableSum.step x.1 x.2)
```

The conclusion includes the installed position and a rule for the
remaining instructions. If the caller reaches its own postcondition
in `k` instructions after a successful return with `answer x`, then it
reaches that same postcondition from function entry in `steps x + k`
instructions. The theorem also gives the corresponding substitution
in an arbitrary Wasm suffix and the separate insufficient-budget rule.
Run `make x86-verified-check` to check this theorem, `Madd.export_rule`
and `Det.export_rule` against the linked files.

Run `make x86-installed-proofs` to check
[three linked programs](../x86/DirectX86/InstalledFiles.lean). The
[execution rules](../x86/DirectX86/Execution.lean) use the same interface
for both code generators.

| Start with | Result |
| --- | --- |
| `Artifacts.verified_calls` and successful `compileVerified` | `CorrectAt` for every definition on all three automatic paths |
| `Artifacts.checked_calls` and successful `compileObject` | `CorrectAt` for each definition passing `Image.verifyCall` |
| `Artifacts.all_calls` and successful `compilePure` | `CorrectAt` for every defined function, including private helpers |
| `Artifacts.calls` and successful `compileObject` | `CorrectAt` at any definition satisfying `hasCallProof` |
| `CorrectAt` and the matching function entry in the table | [CorrectAt.window](../x86/DirectX86/ExecutionWindow.lean) for a call inside a live caller |

For every argument vector the proof supplies a result word independently
of the machine setup. `WordResult.unique` identifies it at any sufficient
Wasm fuel. The source store is unchanged. `Continues` lets the caller
replace the call by that word above any previous operand stack tail,
with arbitrary remaining instructions. Given a mapped frame, argument
buffer, temporary space, restart assumptions and sufficient budget,
the modeled machine returns to the caller with that same result in slot zero. A short
budget leads to status 4 in five instructions at the function entry.

The window rule starts two instructions earlier than the call instruction.
It includes argument setup, the call, the callee, the status test and
the following branch. On success it preserves the caller's remaining
slots and gives the source continuation. On insufficient budget it
reaches the error branch destination in ten instructions. An application
still has to provide the window and its mapping, the ABI preconditions,
and the source function lookup.

### Worked example with complete compiler equality

`make x86-madd-proof` builds and links [a three-argument multiply-add
module](../x86/DirectX86/Madd.lean), checks the following file proofs,
audits their dependencies, and executes two calls.

```sh
make x86-madd-proof
./build/x86/madd/madd madd 6 7 5
./build/x86/madd/madd madd 18446744073709551615 2 3
```

The results are 47 and 1. Arithmetic wraps modulo 2⁶⁴.

[The file proof](../x86/DirectX86/MaddFile.lean) is a small example of
composing the compiler and artifact theorems.

1. `decoded` identifies the Wasm input from its encoding and the decoder
   round trip. `image` evaluates generation, patching and instruction
   validation in the kernel and compares the entire text and entry array.
2. `files` reconstructs the metadata and ELF layout, and verifies the
   linked code and descriptor. `exact_object` concludes
   `Object.compileObject wasm = .ok obj.contents`. This covers the header,
   frame instructions, trap paths, padding and tables too.
3. `linked_body` locates the register body in the linked executable.
   `correct` combines that fact with compiler equality and the all-input
   theorem for `a * b + c`. It proves execution of the expression under
   the register assumptions on the continuation.
4. `linked_call` and `native_madd` cover execution from the linked entry
   through return. The 185-byte function requires 40 bytes for the frame,
   24 for the saved registers and return address, and 16 for temporary
   words. With at least 80 budget bytes it executes 37 instructions and
   returns status zero. With less it returns status 4 in five instructions
   and leaves memory unchanged. The dynamic loader and C driver remain
   outside these theorems.

#### Verified calls on the register path

[Artifacts.compiled_register](../x86/DirectX86/CompiledRegister.lean)
applies to every selected register tree. Supply the file theorem, entry
table, compiler image equality, definition lookup and selection equality.
It yields exact object equality, the linked function extent, the frame
size and charge, and rules for both the short-budget and successful paths.

The result word is the evaluation of the selected expression on the
incoming vector. The same word occurs in the `Wasm.run` result and in the
updated vector after the machine return. The Wasm fuel increment can
depend on the function. It is independent of the input words, store and
host. The machine instruction count includes the moves executed by taken
expression arms.

1. [Selection](../x86/DirectX86/SelectBody.lean) produces a tree over
   parameters and constants. The compiler still checks the instructions
   against the full local types. It reserves the declared capacity but
   skips initialization of locals that the register tree never reads.
2. [The linked window](../x86/DirectX86/RegisterFile.lean) includes
   argument copies, loads into RDI, RSI and RDX as needed, the assembled
   expression, the result store and the normal path to the epilogue.
3. [Register.run](../x86/DirectX86/RegisterRun.lean) handles a tree
   starting at any suitable offset in an executable mapping. For a binary
   operation it evaluates the right side first, saves the result, then
   evaluates the left side. The [induction](../x86/DirectX86/RegisterTree.lean)
   preserves all previously saved words. A selection evaluates both arms
   and the test, then executes a conditional jump and possibly a move.
4. [Register.interval](../x86/DirectX86/RegisterInterval.lean) includes
   the parameter loads and the store into the first slot after the
   parameters. [The call rule](../x86/DirectX86/RegisterCall.lean)
   adds the copies, frame admission and return. In addition to the
   ordinary mapped frame, the caller supplies `peak t` mapped words
   immediately below it. The charge includes these words. They may
   initially hold any values and must be disjoint from the instance
   field, vector and code.

#### What a caller can reuse

Both whole-call rules conclude [Copy.Success](../x86/DirectX86/StackCall.lean).
They restore RBX, RBP and R12 through R15 and advance the incoming RSP
by eight bytes for the popped return address. RAX holds the status.
The budget field again contains the incoming balance. The caller can
read the result in vector word 0 and reuse the remaining input words.
Each vector word retains its read and write permissions.

[CallerMemory](../x86/DirectX86/CallerState.lean) transports each old
Rattle `PointsTo` assertion whose bytes are disjoint from three write
regions. These are the stack from the bottom temporary word up to the
incoming RSP, the eight-byte budget field, and the first vector word.
This includes execute permission on the caller's continuation and
read or write permissions on other objects. The saved return word
itself is outside the write region. The proof tracks each write through
[allocation, evaluation and refund](../x86/DirectX86/CallerMemory.lean).

### A whole function body on the stack path

The [determinant module](../x86/DirectX86/Det.lean) exports
`det(a, b, c, d) = a*d - b*c` modulo 2⁶⁴. Its four parameters put it
outside the register selector. `Det.stack_path` proves this choice.

```sh
make x86-det-proof
./build/x86/det/det det 5 2 3 4
./build/x86/det/det det 1 2 3 4
```

The results are 14 and 18446744073709551614. The second determinant is
−2, printed as an unsigned word.

[The file theorem](../x86/DirectX86/DetFile.lean) starts from the
58-byte Wasm file. `Det.exact_object` identifies every byte of the
1,120-byte object. The [image equality rule](../x86/DirectX86/ImageProof.lean)
checks the code and entry table before reusing the object reconstruction
theorem. `Det.correct` locates the linked text and descriptor, checks the
80-byte charge and 56-byte reservation and identifies the 147-byte body
starting at offset 98 of the 305-byte text.

[The body proof](../x86/DirectX86/DetBody.lean) composes four local
reads, two multiplies and a subtraction. All 20 fetched instructions
are covered. Slots 0 through 3 contain the arguments in source order.
The initial contents of scratch slots 4 through 6 are arbitrary.
`Det.computes` states that the resulting slot 4 holds exactly the word
returned by `Wasm.run` for any host and store and every positive fuel.
[Frame entry](../x86/DirectX86/Frame.lean) uses fixed displacements for
up to eight arguments when the function has no extra locals. A function
with one scalar result also uses fixed
displacements up to 64 combined slots. It emits a load of zero and a
store for each extra local.  Other frames use counted loops to copy
incoming arguments and zero the locals.  The epilogue uses fixed
displacements for one result and a counted loop for several results.

`Det.native_determinant` combines complete compiler
equality with execution from the linked entry to the saved return
address. The caller maps the 305 bytes at any suitable address and
supplies the [machine preconditions](../x86/DirectX86/CallFile.lean).
The instance budget, argument vector, stack frame and saved words must
be aligned, mapped below 2⁴⁷ and disjoint. The proof uses the
[store-fault policy](#saving-and-restoring-the-callers-registers)
for the budget writes.

| Successful path | Fetched instructions |
| --- | ---: |
| Compare the budget, charge it, save registers and reserve space | 9 |
| Copy four argument words from the vector to the frame | 8 |
| Compute the determinant | 20 |
| Write the result, clear the status and skip the trap handlers | 4 |
| Refund, release, restore and return | 5 |
| Total | 46 |

With at least 80 budget bytes, the caller receives status zero and the
determinant in vector word 0. The remaining vector words, budget, saved
registers, kernel state and trace are preserved. The instruction count
excludes interrupts and restarts. With less than 80 bytes, `Det.rejected`
proves return with status 4 in five instructions and no memory changes.
That path requires no store-fault policy. These theorems start with code
mapped in the Rattle machine. The C driver, ELF loader and decimal
formatting remain outside their scope.

#### From compiler success to a complete call

For an i64 expression on the stack path, use
[Object.compiled_stack_call](../x86/DirectX86/CompiledCall.lean).
It takes the decoding and compilation equalities, a function lookup,
the stack selection and a successful [source recognition](../x86/DirectX86/Recognize.lean).
The proof is generic in the input file, module and function index.
The recognizer accepts at most eight i64 arguments, no additional
locals, a single i64 result and expressions made from arguments,
constants, add, subtract, multiply, AND, OR and XOR.
[Slot.recognized](../x86/DirectX86/RecognizeProof.lean) recovers the
original instruction stream, including operand order.

Compilation checks the patched bytes from the first argument copy
through the jump to the epilogue. The
[proof of those checks](../x86/DirectX86/CheckedExpression.lean)
recovers the required capacity, copy rules and expression semantics.
For any unchanged installation of the object text the theorem gives
the entry, extent, frame size and charge, and relates every successful
machine call to the source result. For `k` arguments the instruction
count is `18 + 2*k + t.steps`.

Use `Artifacts.compiled_call` when the installed file and exact compiler
image are known. See `Det.linked_call` for an application. It needs no
second byte check for this function.  For every defined function,
including unrecognized bodies and register code,
[Artifacts.compiled_frame](../x86/DirectX86/CompiledFrame.lean) proves
the frame layout and the complete short-budget return. The frame size
comes from offset 34 and the charge from offset 1. The latter includes
temporary stack space used by the register code. `Det.rejected` uses
this rule. Imported functions have separate dispatch stubs.

#### A reusable function proof

`Det.certified` applies [`Artifacts.stack_function`](../x86/DirectX86/StackArtifact.lean).
It needs no determinant-specific byte offsets. For another function,
supply the file and compiler equalities, the frame checks, a function
lookup, a matching signature and expression, and the selector's decision
to use the stack path. Then prove `checkStack` by kernel reduction.

The check takes the function index including imports. It reads the entry
table, computes the length of the compiler's prologue, checks the frame
capacity, and compares the body with the bytes at `lx_code`.
The interval must end within the function. The resulting [function
rule](../x86/DirectX86/StackFunction.lean) relates Rattle execution of
that interval to `Wasm.run` for every argument vector. Its current
signature is any number of i64 parameters, no additional locals and
one i64 result. [The expression checker](#checking-an-expression-once-for-all-inputs)
determines which bodies it covers.

[StackArtifact.call](../x86/DirectX86/StackInvoke.lean) extends this
proof through the return.  Prove `checkCall` by kernel reduction.
It checks the function extent, size and charge, each scalar copy
encoding and the exact linked interval through the normal exit jump.
The resulting `RunsLinked` theorem gives the same output word for the
machine call and `Wasm.run`. It takes the entire mapped function as
input and needs no separate semantic premise for the copies. The
[composition proof](../x86/DirectX86/StackCall.lean) uses the arithmetic
interval's guarantee that memory outside its slots is preserved.

### A value live across a native call

Run `make x86-det-plus-proof` to emit, compile, link, prove and execute
the [two-function module](../x86/DirectX86/DetPlus.lean).

```sh
build/x86/det-plus/plus detPlusOne 5 2 3 4
# 15
build/x86/det-plus/plus detPlusOne 1 2 3 4
# 18446744073709551615
```

The wrapper computes `1 + (a*d - b*c)` modulo 2^64. It pushes the one
*before* the four arguments. This makes it necessary to prove that the
callee leaves a live operand alone. Both functions have four arguments,
so this example uses an out-of-line call on the stack path.

[DetPlus.image and exact_object](../x86/DirectX86/DetPlusObject.lean)
connect the actual Wasm file to the complete object. The 596 bytes of
text have entries at 0 and 305. [compile_stages](../x86/DirectX86/CompileStages.lean)
splits the equality into generation, decoding, displacement checks,
call checks and image validation. The proposed boundary bits have to
agree with the full Rattle walk. The proof enumerates *all* E8 bytes
in the text and proves the compiler's check at each candidate. This
file has just one, at 496.

[DetPlus.native_body](../x86/DirectX86/DetPlusFile.lean) identifies
the linked 133 bytes starting at 403 and relates them to the Wasm
result for all four input words. The incoming copies have already
populated locals 0 through 3. The remaining five slots start arbitrary.
The caller needs the mapped callee, a prepared stack and instance,
the restart policy and at least 80 units of remaining budget.

| Instructions | What the proof follows |
| ---: | --- |
| 10 | [Load the one and copy the four locals](../x86/DirectX86/DetPlusInput.lean) into slots 4 through 8. |
| 3 | Pass the instance and the address of slot 5, then push the return address and enter the determinant. |
| 46 | Execute the linked callee through return, restoring its budget and writing the determinant in slot 5. |
| 2 | Test the returned status and fall through on zero. |
| 4 | [Add the preserved one](../x86/DirectX86/DetPlusBody.lean) and the result, leaving their sum in slot 4. |

The [caller rule](../x86/DirectX86/CallerRun.lean) recovers the caller's
whole slot array. Its [source counterpart](../x86/DirectX86/CallContinuation.lean)
allows arbitrary operands below the arguments and arbitrary subsequent
Wasm instructions. The step count of 65 includes the nested invocation
and ends at offset 536, before the wrapper copies its result out.

[DetPlus.native_call](../x86/DirectX86/DetPlusFile.lean) extends the
result to 91 instructions from entry through return.  The other
26 instructions are nine for frame entry, eight to copy arguments,
four to deliver the result and jump, and five to refund the budget
and return. The theorem covers every input vector of at least four
words. It requires a mapped wrapper, a mapped [callee stack
area](../x86/DirectX86/Subframe.lean), the stated separation and
restart assumptions and an initial budget of at least 176. The
wrapper reserves 96 and the determinant needs the remaining 80.

The result is in word zero of the original vector, with all other
vector words intact. The caller gets status zero, its return address,
the post-return stack pointer, preserved nonvolatile registers,
unchanged kernel and trace, and the whole budget back.
[Copy.invokeNested](../x86/DirectX86/NestedCall.lean) proves these
facts using [the memory preserved across nested calls](../x86/DirectX86/NestedMemory.lean).
The return proof uses the actual output and exit bytes. The same
file theorem covers all three ranges of the initial budget.

| Budget | Instructions | Outcome |
| --- | ---: | --- |
| 0–95 | 5 | The outer guard returns status 4 with memory unchanged. |
| 96–175 | 42 | The determinant rejects the call. The wrapper skips its result copy, refunds 96 and returns status 4 with the entire external vector intact. |
| 176 or more | 91 | Both functions succeed, the result replaces word zero and the caller gets status zero. |

[The failure rule](../x86/DirectX86/NestedFailure.lean) preserves
memory outside the active stack and budget field. The [specialization](../x86/DirectX86/DetPlusInvoke.lean)
uses the actual taken branch from the status test to the outer exit.
[The native check](../x86/nested.c) exercises budgets 0 through 177
and the largest 64-bit value. It compares every vector word, including
a fifth word beyond the arguments, and the final budget.

### Locating a verified expression in compiler output

[Object.compiled_body](../x86/DirectX86/SelectedProof.lean) applies to a
function for which [selection](../x86/DirectX86/SelectBody.lean) succeeds.
Supply the source decoding, compilation equality, function lookup and
selection equality. The theorem identifies the inner code by its entry,
the length of the prologue and argument loads, and the length of the
chosen body. The interval must fit before the next entry or the end of
the code. The compiler validates it on the final patched text.

For every tuple of words the theorem supplies one result shared by a
Talos execution and a Rattle register continuation. The initial Wasm
store and host are arbitrary. The machine rule assumes arguments in
registers and enough stack for the expression. It ends before the store
of the result into the frame. The next section covers operations in the
general stack translation.

## Arithmetic on the operand stack

[Slot.implements](../x86/DirectX86/SlotLower.lean) relates a single
general stack operation to the corresponding four machine instructions.
It covers i64 add, subtract, multiply, AND, OR and XOR. Supply the slot
index and a proof that `Slot.verified` accepts the operation there.
The theorem gives three facts that share the same result and bytes.

1. For a well-typed pair of operands above the block base, the compiler
   appends those bytes, updates the frame's maximum slot count and
   replaces two i64 stack types with one. The incoming code, unrelated
   stack types and enclosing function are arbitrary.
2. [The Talos step](../x86/DirectX86/SlotProof.lean) takes its right
   operand from the top of the stack. It preserves the store, parameters,
   locals and remaining stack.
3. Given executable bytes and two adjacent aligned readable slots at
   the specified offsets from `RSP`, with the first slot writable,
   Rattle fetches and executes the two loads, the operation and the
   store. The result replaces the left operand. The postcondition
   specifies the memory update and all general registers. Flags may
   change. A continuation can use `Dispatch.Reaches.halts`.

[Segment.shift](../x86/DirectX86/LinearShift.lean) handles all three
variable i64 shifts with the same pair of operand loads and result store.
[ShiftKind.correct](../x86/DirectX86/VariableShift.lean) proves that the
low six bits of CL give the Wasm count modulo 64. Arithmetic right shift
replicates the sign bit, including for inputs above 2⁶³. The instruction
proof allows either behavior for the overflow flag after SAR.

[The instruction rule](../x86/DirectX86/SlotOps.lean) allows the
compiler's fixed four-byte displacement even when the same instruction
can use a shorter encoding. It checks membership in Rattle's set of
portable encodings for 64-bit mode.

Run `make x86-slot-proofs` to check the linked arithmetic intervals
in all three commands. [A scanner](../x86/slots.mjs) proposes offsets
and a shared dictionary of instruction bytes. [The kernel check](../x86/DirectX86/SlotFile.lean)
verifies each dictionary entry against the compiler and Rattle, then
checks each interval in the linked executable. The checks enforce the
expected counts, non-overlap and containment in the linked text.

| [File theorems](../x86/DirectX86/SlotFiles.lean) | Intervals |
| --- | ---: |
| `CopyFile.Slots.arithmetic` | 100 |
| `SumFile.Slots.arithmetic` | 391 |
| `SumFpFile.Slots.arithmetic` | 1,192 |

### Composing two blocks

Each file also has a `composed` theorem. Rows 44 and 45 of the checked
arithmetic table locate two adjacent intervals that form a 55-byte
multiply-add. For arbitrary 64-bit words `x`, `y` and `z` in slots 13
through 15, [the proof](../x86/DirectX86/SlotPairFile.lean) compares
eight fetched instructions with Talos execution of
`[.mulI64, .addI64]`. Both yield `x + y * z` modulo 2⁶⁴.

[The composition rule](../x86/DirectX86/SlotPair.lean) uses the first
store to establish that the second block reads the product. It also
proves that the store preserves the left operand and the second
instruction sequence. The assumptions include non-aliasing address
translation, mapped code below the operand slots, adjacent aligned
readable words, and write access to the first two slots. The
postcondition includes a readable result in slot 13.

These rules apply when execution reaches a checked interval with the
specified operands. They do not prove reachability, that the scanner found
every operation, or correspondence of all surrounding control flow to a
particular source instruction. When the compiler changes, inspect changes
in the counts before updating the file theorems.

### Composing straight-line stack code

[`Slot.Segment`](../x86/DirectX86/Segment.lean) packages the three steps
of a proof together. The input and output points describe stack types,
Wasm values and every word of the native frame. The context fixes the
module, compiler frame, block base, frame capacity, parameters and locals.

1. Build individual segments with [`Segment.localGet`, `Segment.literal`
   and `Segment.binary`](../x86/DirectX86/SegmentOps.lean). For a local read
   prove the type and its agreement with the corresponding machine word.
   Supply the slot bounds and the encoding check at the given displacement.
2. Use `left.append right` when the output point of the first segment
   is the input of the second. This appends both the Wasm and native
   programs, takes the larger slot requirement and adds the instruction
   counts. The storage proof keeps all remaining code and frame words
   available across writes.
3. Use `segment.lower` at a block boundary to obtain the exact
   `Native.sequence` transition. The incoming stack height must equal
   the block base. Use `segment.exec` to obtain Talos fallthrough for
   every positive fuel and any host and store. Use `segment.native` to
   obtain the [Rattle execution rule](../x86/DirectX86/Interval.lean)
   with arbitrary code before and after the segment. Its postcondition
   gives the updated frame, preserved stack pointer and next instruction
   address. It makes no promise about scratch registers or flags.

### Checking an expression once for all inputs

[`Slot.Expr.correct`](../x86/DirectX86/StackExpr.lean) applies to every
accepted tree of i64 local reads, constants and the six binary operations.
`Expr.accepts` checks local types, frame bounds, immediate
sizes and machine encodings. It uses no argument values. Match the tree's
`program` to the source instructions and the initial i64 locals to the
frame words. The theorem yields the exact `Native.sequence` result, the
slot bound, Talos evaluation and Rattle execution with the same result
above the initial operand stack. Every word below the result is preserved.

The key induction case compiles the left subtree, then evaluates the
right subtree one slot higher. The right subtree preserves the left
result. The binary operation takes its left argument from the lower
slot.  In [the determinant proof](../x86/DirectX86/DetBody.lean),
`Det.certificate` shows that the checker accepts seven slots and
rejects six.  `Det.from_expression` uses the accepted expression.
`Det.segment` also specifies the final contents of the scratch slots.

### From locals to a record address

Run `make x86-record-proofs` to check [the three `childAddress`
theorems](../x86/DirectX86/RecordFiles.lean). Each starts from a Wasm
file, an object and a linked command. [The file rule](../x86/DirectX86/RecordFile.lean)
locates the release helper at definition index 1, function index 4 after
the three imports. It reads the entry and its successor from the descriptor
and checks that all 105 bytes lie between them. In the branch for a set mask bit, the first five
Wasm instructions compute the address of a record's child.

```wat
local.get 3
local.get 9
i64.const 8
i64.mul
i64.add
```

Each `compiledChild` theorem also checks [the stack compiler's
output](../x86/DirectX86/RecordLower.lean). The release helper declares
13 i64 words including its parameter. Starting with an empty operand
stack, `Native.sequence` on this prefix appends exactly the 105 linked
bytes, leaves one i64 on the type stack and updates the peak to the
maximum of its old value and 16. The initial byte buffer, labels,
fixups and enclosing targets are arbitrary. [The straight-line
rule](../x86/DirectX86/PlainList.lean) reduces the iterative compiler to
individual stack operations. The file theorem checks the prefix in
isolation. It does not derive the offset by compiling the enclosing loops.

[The execution proof](../x86/DirectX86/RecordSlot.lean) starts 50 bytes
before the multiply in row 44. Six instructions copy the payload address, the index and the
constant 8 into slots 13, 14 and 15. The eight instructions above then
leave `payload + index * 8` in slot 13, modulo 2⁶⁴. The Talos result is
the same word on top of the original operand stack.

The rule assumes matching source locals 3 and 9 and [16 readable and
writable words](../x86/DirectX86/Cells.lean) starting at an aligned
`RSP` below 2⁴⁷. The executable interval lies below this frame and the
address translation must preserve disjointness. The rule ends after
105 bytes, before the conversion to an i32 address and the child load.
It leaves reaching this branch with that frame to the caller.

For a reusable continuation, each command exports `childSegment`.
[The five-step construction](../x86/DirectX86/RecordSegment.lean)
uses the three constructors above. It accepts any frame of at least
16 words with the required local layout and an empty operand stack.
Afterwards slot 13 holds the address, slot 14 the product and slot 15
the constant 8. All other frame words are preserved.

### Following changes to locals

Run `make x86-local-proofs` for the next intervals in the same three
executables. [The file theorems](../x86/DirectX86/LocalFiles.lean)
use [the source loop](../x86/DirectX86/RecordUpdates.lean) to identify
both sides of the load and the instructions just before the back edge.

| Theorem | Wasm operation | x86 bytes | x86 instructions |
| --- | --- | ---: | ---: |
| `loadAddress` | Compute the child address and wrap to i32 | 123 | 17 |
| `loopUpdates`, first part | Set local 10 from the loaded word and push it again | 32 | 4 |
| `loopUpdates`, second part | Increment local 9 modulo 2⁶⁴ | 77 | 10 |

[The conversion](../x86/DirectX86/Wrap.lean) writes EAX, which clears
the upper half of RAX. The resulting frame word is the zero extension
of the low 32 bits of `payload + index * 8`. The readback rule starts
with the loaded word already in slot 13. The increment rule starts
with an empty operand stack and a matching local 9. Reaching either
point, including the intervening load and control flow, is a separate
obligation.

[`Slot.Flow`](../x86/DirectX86/LocalFlow.lean) records the updated
Wasm parameters and locals alongside the output frame. It handles
`local.set` and `local.tee`. Use `Segment.flow` for a segment that
preserves the locals, then `Flow.append` to compose at the new context.
The resulting proof covers the compiler, the Wasm continuation and
the native interval. The two updates above use
[the same generic rules](../x86/DirectX86/RecordLocal.lean).

### A record read across a memory guard

Run `make x86-load-proofs` for [the three `childRead` theorems](../x86/DirectX86/LoadFiles.lean).
Each checks one 210-byte interval in the linked release helper, starting
at the first instruction of the address expression. [The file rule](../x86/DirectX86/RecordReadFile.lean)
identifies the same nine instructions in the source branch.

```wat
local.get 3
local.get 9
i64.const 8
i64.mul
i64.add
i32.wrap_i64
i64.load
local.set 10
local.get 10
```

[The compiler proof](../x86/DirectX86/RecordRead.lean) starts with an
arbitrary builder, empty operand stack and the release helper's local
layout. It establishes the exact `Native.sequence` transition. The
55-byte load inserts one fixup to the frame's bounds label at byte 36
within the load. [The relocation proof](../x86/DirectX86/RecordLoad.lean)
applies `Native.put32` and checks the result against the linked bytes.
It also checks that the branch's destination and status handler are
inside the release helper.

For a matching source and machine frame let `a` be the low 32 bits of
`payload + index * 8`. If `a + 8 ≤ pages * 65536`, all 33 instructions
run through to the next program counter. The word at `a` becomes both
local 10 and the top operand. [The execution rule](../x86/DirectX86/AcrossLoad.lean)
keeps the rest of the frame as specified by the three segments, preserves
memory outside the frame, and leaves every general register except
RAX, RCX and RDX unchanged. The source rule accepts any continuation.

[The load rule](../x86/DirectX86/LoadRun.lean) proves both outcomes
for arbitrary i32 addresses and offsets, subject to the encoding check.
It uses [the unsigned comparison](../x86/DirectX86/Bounds.lean) of the
64-bit exclusive end with the byte length, including at 65,536 pages.
Equality succeeds. An out-of-bounds access traps in Talos. On x86,
eleven instructions from the start of the load reach the shared exit
with status 2, without reading the data word. The successful load
takes twelve instructions.

The caller supplies entry to this branch, an addressable stack, at most
65,536 pages and the matching page count at R12 + 8. Success also
requires a mapped memory base at R12 and the corresponding readable
data word. These reads are aligned, below 2⁴⁷ and separate from the
frame. The trap rule needs the mapped handler. The loop proof below composes the successful path. Unaligned
accesses and executing the shared exit are separate obligations.

### Entering the slot loop and returning to its header

The same target checks `loopEdges` for each linked command.
[The file proof](../x86/DirectX86/RecordLoop.lean) places the 210-byte
read between the header and increment, within one function. It checks
the zero-parameter loop and block, the header's four Wasm instructions
and the loop's five-instruction tail.

| Native interval | Operation | Successors relative to the header |
| --- | --- | --- |
| 86 bytes at the header | Compare the index in local 9 with the width in local 6 as unsigned words | Enter at +86 in 13 instructions if the index is smaller, otherwise exit at +1,272 in 14 |
| 82 bytes at +1,190 | Increment local 9 and execute `br 0` | Return to the header in 11 instructions |

[The header compiler rule](../x86/DirectX86/GuardHeader.lean)
works for arbitrary enclosing labels with the given local layout.
[The execution proof](../x86/DirectX86/GuardRun.lean) follows
`cmp`, `setae`, `movzx` and the test of the low 32 bits. It uses the
same i32 result that Talos consumes at `br_if 1`.
[The back-edge rule](../x86/DirectX86/LoopBranch.lean)
carries the updated local into the source break and the compiler
fixup. [The machine rule](../x86/DirectX86/LoopBack.lean) computes
the negative displacement from the end of the jump. This checks both
ends of the loop. The induction below accounts for the work between them.

### Induction over the linked loop

Each `loopRule` identifies [one contiguous 1,272-byte slice](../x86/DirectX86/LoopCertificate.lean)
and the full Wasm loop at the corresponding position in the release
helper. The first 86 bytes test the index. The next 1,104 implement
the body. The last 82 increment and jump. The theorem has two uses.

- When the index is already at least the width, `Valid.stop` reaches
  the loop exit in 14 instructions, and Talos breaks to the enclosing
  block. This case requires no proof about the body.
- For an arbitrary index up to the width,
  [`Loop.iterations`](../x86/DirectX86/LoopInduction.lean) needs an
  invariant preserved by the frame rules, and a proof of one pass
  through the intervening body. It then proves that native execution
  reaches the exit and the Talos loop produces the corresponding
  store, locals and index equal to the original width. The proof
  handles all 64-bit widths. An increment occurs only when the index
  is strictly smaller than the width, hence cannot wrap.

The body proof starts after the comparison with the scratch words
it writes. It must follow all native outcomes to the increment, keep
the index and bound, match the body in Talos for any continuation,
and establish the invariant for the next iteration. Given a body
fuel threshold, that threshold plus the remaining iteration count
plus two suffices for the Talos loop. The number of x86 instructions
can depend on intermediate states. [`Path.halts`](../x86/DirectX86/LoopPath.lean)
composes those finite paths with a terminating continuation. The three body paths are proved below.

### Recompiling the complete loop

[`Loop.verify_loop`](../x86/DirectX86/LoopCompile.lean) links two
results at a common file position. The first gives the concrete
compiler and linker outputs. The second gives the execution result for
the scalar fields described below.

The compiler step runs `Native.sequence` on the whole decoded loop
with thirteen i64 locals, an empty operand stack and a nesting limit
of eight. The enclosing block ends at +1,272, the bounds handler starts
at +6,287 and the shared exit starts at +6,307. The theorem gives a
successful result with an empty stack, sixteen slots and 1,272 bytes.
The native linker resolves the branches using the linked file's suffix
through the shared exit. All 1,272 output bytes must equal the file
slice, including bytes on paths skipped by the scalar-field proof.
This rule recompiles one statement in a specified layout.  The
[command image proofs](#what-the-command-file-proofs-establish) check
all function offsets and bytes by compiling the entire module.

The [assembler](../x86/DirectX86/Assembler.lean) appends one chunk at a
time during kernel reduction. The compiler simplification theorem
`emitChunk_runtime` proves equality to a fold of byte pushes on any
initial buffer, allowing the executable compiler to retain its existing
array implementation.

### Complete loop execution for scalar fields

The [three `scalarLoop` theorems](../x86/DirectX86/ScalarFiles.lean)
discharge the body premise when the remaining record fields are scalar.
Each ties the same Wasm loop to the 1,272 bytes in its own linked file.
For example, `SumFile.scalarLoop` gives [`ScalarRun`](../x86/DirectX86/ScalarRun.lean)
for the loop in the running sum's release helper.

Start with an empty operand stack, a parameter and twelve locals.
The index, width and mask in locals 9, 6 and 7 must match their frame
words. The frame needs at least fifteen words and the usual code and
memory permissions. Assume the index is at most the width. For each
remaining index `k`, bit `k % 64` of the mask must be clear. A zero mask
suffices for every width, although the enclosing helper skips the loop
entirely for a zero mask. A nonzero mask can have a clear suffix.
No premise about the child pointer or the heap
is needed. Talos needs at least the number of remaining iterations plus
two units of fuel.

[The body proof](../x86/DirectX86/ScalarLoop.lean) follows the two local
reads, variable shift, mask, comparison and branch. Each pass skips the
933-byte child arm in 25 instructions after the header. The proof
allows every flag outcome permitted by the model. At the exit the index
equals the original width. The Wasm store, parameters and other locals
are unchanged. The machine preserves the other frame words except
scratch words 13 and 14, the general registers except RAX and RCX, and
memory outside the frame. The conclusion holds for every initial
index and width satisfying the assumptions. It says nothing about
whether a particular command will enter the loop with such a mask.

### Marked fields and heap writes

The [three file specializations](../x86/DirectX86/RefFiles.lean)
are `CopyFile.fieldScan`, `SumFile.fieldScan` and `SumFpFile.fieldScan`.
Each [proof](../x86/DirectX86/RefCertificate.lean) includes the
source statement, compiler result, link result and execution rule at
one file position. No proof about execution of the loop body is
required from the caller.

For a direct application, take the `ScanRun` from the file proof.
Use [`Plan.run`](../x86/DirectX86/RefPlan.lean) with an initial
register file, machine view and Wasm snapshot. Start at the header
with sixteen or more frame words and an empty Wasm operand stack.
The index and width must match their frame words, with index at most
width. Supply enough Talos fuel for the difference plus four.
For a marked field, the memory has at most 65,536 pages and the
address of the shared exit must be below 2⁴⁷. The frame, context,
code and accessed heap words must have the specified alignment,
separation and permissions.

| Current field | Required input | Body instructions | Effect before increment |
| --- | --- | ---: | --- |
| Mask bit clear | Matching mask | 25 | Skip the child arm |
| Mask bit set and child zero | In-bounds slot containing zero | 70 | Set the child local to zero |
| Mask bit set and child nonzero | In-bounds slot and valid child header with count one | 172 | Write the previous pending head to the count field and make the child the new head |

The [functional walk](../x86/DirectX86/RefTrace.lean) uses bit
`index % 64` of the mask. Each read wraps its address to 32 bits
as in Wasm. The tag is at child minus 48 and the count at child
minus 40. [The live path](../x86/DirectX86/RefPath.lean) reads the
slot, tag and count before the write. The masked and null paths
never write the heap. The [store proof](../x86/DirectX86/StoreCertificate.lean)
also relates the emitted store and its bounds fixup to the linked
55-byte sequence. An out-of-bounds store reaches the status-2 exit
without a heap write. The scan theorem covers successful iterations.
Invalid tags, other counts and traps are outside its preconditions.

`Plan` uses only initial memory facts. It requires later reads and
writes to be disjoint from earlier writes. [`Ready`](../x86/DirectX86/RefReady.lean)
allows the caller to reestablish the next field's resources after a
specified store. For a suffix containing only scalar and null fields,
[`nullLoop`](../x86/DirectX86/NullFiles.lean) gives a simpler rule
from one range condition on the marked slots. It needs the remaining
iteration count plus three units of fuel.

[`scan_run`](../x86/DirectX86/RefRun.lean) reaches the exit at +1,272
with the original width as index. The Wasm store, locals and x86 frame
are given by the same walk. General registers other than RAX, RCX and
RDX are preserved. `History.keep` carries memory assertions outside
the frame and the exact write set through the scan.
[`History.link`](../x86/DirectX86/RefResult.lean) recovers the
stored word and write permission in the final state whenever no later
write overlaps it. To use this inside a complete command proof, one
must still reach this header with the stated resources and handle
the continuation after the exit.

### Compiling and calling the enclosing block

The [`recordScan` theorems](../x86/DirectX86/CountedFiles.lean) start
34 bytes earlier. They take the entire record arm from the decoded
function, including initialization of local 9 and the enclosing Wasm
block. The proof compares the regenerated 1,306 bytes with the executable
at the same position used for execution. The block compiler allocates
its own exit label. Only the shared exit and bounds handler positions
are supplied by the enclosing layout.

[The production pass](../x86/DirectX86/SequenceAppend.lean) can be
split at any instruction boundary in its input list. If a prefix
leaves the original type stack, `Native.sequence_balance` runs the
suffix on the exact intermediate builder. If the prefix closed the
path or failed, `sequence_closed` and `sequence_failure` show that
appending instructions cannot change the result. The proof includes
structured control. A new invocation resets its operand stack base,
so a prefix leaving extra operands needs the continuation from
`sequence_split` instead.

[The region check](../x86/DirectX86/CountedCompile.lean) returns both
the linked equality and this compiler continuation. The equality covers
the checked layout. Appending to the builder carries unresolved fixups
forward. Linking a different enclosing layout requires a fresh link
proof.

Use [`CountedRun`](../x86/DirectX86/CountedRun.lean) with an arbitrary
initial index, the initial resources for the reset snapshot and at
least width plus five units of Talos fuel. After four initialization
instructions the scan starts at zero. The outer block consumes the
loop's break, so the result gives a Talos equality for every suffix.
The native result at +1,306 composes with the next segment by
`Path.bind`.

### Composing a region inside the compiler

[Native.Stage](../x86/DirectX86/Stage.lean) pairs two facts. Its
`compiled` field says that running the actual sequence compiler takes
the input builder to the specified output builder with the original
type stack. Its `run` field advances the machine to a related source
state and preserves the Wasm result for every remaining program.
`Stage.append` requires the same intermediate builder and relation.
Use `Stage.consequence` to change predicates, `Stage.resume` to
continue compilation and `Stage.finish` to obtain fallthrough.

[Loop.composed_scan](../x86/DirectX86/StageSplit.lean) applies this rule
to the four-instruction initializer and the block containing the loop.
[CountedCertificate.staged](../x86/DirectX86/StageCounted.lean)
and [recordStage](../x86/DirectX86/CountedFiles.lean) specialize it to
the three command files under the layout and heap assumptions above.

To find the relevant compiler state for a definition, start with
[Object.compiled_origins](../x86/DirectX86/Origin.lean). Given decoding
and ordinary compilation success it recovers the builder that fed the
linker, the entry offsets and the exact object text.  For each defined
function it identifies the prefix, function compilation and suffix.
The register path retains the separate type-checking pass. The stack
path identifies the entry frame, body pass, result check and exit.
`Origin.resume` uses a balanced stage at that actual body entry to
resume the suffix with the same compiler result. The proof of execution
for the chosen region is an input to this last rule. The origin theorem
alone gives no execution guarantee for an arbitrary function body.

## From a caller to a function entry and back

[Object.compiled_direct](../x86/DirectX86/CallAudit.lean) starts with a
successful decode and a successful `compileObject`. For every instruction
start marked by the decoder walk whose first byte is `E8`, the theorem
finds the preceding setup and the destination in the entry table. It
reads the bytes from the object's text. The check runs on the patched
image and scans instruction starts independently of the fixup list.
An `E8` byte in an immediate is irrelevant. The guarantee covers the
unprefixed direct calls used by this emitter.

[setup](../x86/DirectX86/CallSetup.lean) executes the three-byte move
from `R12` to `RDI` and the eight-byte `lea` that sets `RSI` to
`RSP + 8 * slot`. The next five bytes encode a relative call. Its target
is relative to the end of the 16-byte sequence, for any suitable load
address. [DirectCall.enter](../x86/DirectX86/CallSite.lean) pushes that
return address into a writable word with arbitrary initial contents and
establishes the callee state. The rule needs ordinary execution with
shadow stacks disabled. It handles both Rattle orderings of the check
for an invalid target.

For a defined function, use [PreparedCall](../x86/DirectX86/PreparedCall.lean)
to state the permissions before the push. Apply
[RunsLinked.invoke](../x86/DirectX86/CallResume.lean) for a recognized
stack expression or [RunsRegister.invoke](../x86/DirectX86/CallCompose.lean)
for a selected register tree. On success both return to the instruction
after the call with the original stack pointer, nonvolatile registers,
budget and disjoint caller memory. They relate the result slot to
`Wasm.run`. The count includes one instruction for the call in addition
to the callee. With insufficient budget, `RejectsLinked.invoke` takes
six instructions, returns status 4 and leaves the pushed word in memory.
These rules require the callee's execution theorem and layout.
The caller must also supply the intended Wasm operands.

[Audited.window](../x86/DirectX86/AuditedWindow.lean) takes the
compiler's audit and a mapping of the entire emitted text. It derives
the [Window](../x86/DirectX86/CallWindow.lean) covering all 24 caller
bytes, including the two instructions following the return address.
The linker checks that the error branch goes to the start of the
21-byte exit sequence before the next entry or the end of text. It
also checks that both branch destinations are instruction boundaries.

| Caller instruction | Effect |
| --- | --- |
| `mov rdi, r12` | Pass the instance. |
| `lea rsi, [rsp + 8 * slot]` | Pass the address of the argument vector. |
| `call rel32` | Push the address of the test and enter the callee. |
| `test eax, eax` | Set the zero flag from the low 32 bits of the returned status. |
| `jne rel32` | Continue past the sequence on success or jump to the caller's exit on failure. |

[RunsLinked.through and RunsRegister.through](../x86/DirectX86/CallThrough.lean)
start before the move and finish after the conditional branch. They
add five caller instructions to the verified callee's count.
`RejectsLinked.through` takes ten instructions in total and keeps the
failure status intact. To preserve the instructions after the call,
these rules require the code to lie below the affected stack, budget
and result regions. The success rules still require the input vector
to match the source arguments.

For an import entry the compiler theorem also gives
[SiteTransfers](../x86/DirectX86/ImportCall.lean). Given the represented
arguments at the computed frame address, mapped instructions, stack
permissions and a valid callback field in the instance, the machine reaches
the callback after eight instructions. Two set up the arguments, one
pushes and jumps, and five execute the import stub. The continuation
gets the new return word, the original arguments and the Talos host
invocation for the index in `RDX`.

Run `make x86-window-proofs` to check the 24-byte call intervals in
the linked commands. [The scanner](../x86/calls.mjs) proposes offsets
and vector slots. The [Lean checker](../x86/DirectX86/LinkedWindow.lean)
reads the instructions from the executable and the entry array from
the object. It requires each interval to start after the previous one,
the call to target an entry, and the failure branch to target the
refund sequence. [The file proofs](../x86/DirectX86/WindowFiles.lean)
also fix the number of rows. The counts agree with an independent
disassembly. Exhaustiveness of the scanner is outside these file proofs.

| Linked command | Checked call intervals | Calls to Preview 1 stubs |
| --- | ---: | ---: |
| `sum` | 59 | 4 |
| `sumfp` | 301 | 4 |
| `copy` | 12 | 6 |

[SumFile.calls, SumFpFile.calls and CopyFile.calls](../x86/DirectX86/CallFiles.lean)
apply the eight-instruction transfer rule to the 14 locations in the
last column.  The proofs fix the setup offset, import index, and first
vector slot at each site.  For example, `sum` passes slot 3 at offset
`0x10c43` to import 0.  The transfer rule assumes the argument
representation and memory mappings above.  Its continuation receives the
pushed return address and source host invocation.  [The command
proofs](#what-the-command-file-proofs-establish) start at `_start` and
cover each request the execution makes.  They assume the general WASI
host implements the imports.  [The static sum](#static-integer-sum) proves
that interface from the linked host instructions.

### Composing an import with a continuation

[Object.compiled_imports](../x86/DirectX86/ImportProof.lean) starts with
successful decoding and compilation of the same input. For every import
index `i` it gives the function entry at `22 * i` and a
[Dispatch.Handles](../x86/DirectX86/Dispatch.lean) proof for the 22 bytes
at that offset in the object's text. The compiler checks the final entry
offset and the patched bytes. Rattle's portable encoder identifies the
variable immediate. The kernel checks the other six instructions once.

To use the theorem, map that slice executable at the current instruction
pointer. Supply an aligned readable pointer at `RDI + 40`, the dispatch
field of [lx_instance](../x86/native.h). The code, slot and jump targets
must be in the lower 47-bit range. A null dispatch pointer additionally
requires a readable, aligned return word at `RSP`.

| Dispatch pointer | Instructions on the path | Result before executing the continuation |
| --- | ---: | --- |
| Nonzero | 5 | The instruction pointer and `RAX` hold the callback address. `RDX` holds the import index. The instance, argument vector and stack are intact. |
| Zero | 6 | The instruction pointer holds the saved return address. `RSP` has advanced by eight bytes, `RAX` holds `LX_IMPORT` (5) and `RDX` holds the index. |

Both paths preserve the other general registers, memory, trace and
kernel state. Flags can change. The instruction counts exclude interrupts
and page-fault restarts. [The instruction rules](../x86/DirectX86/DispatchOps.lean)
use Rattle's ordinary 64-bit user mode, including disabled control-flow
enforcement. `Reaches.halts` composes the fetched instructions with a
proof of the continuation at the callback or the caller. A proof of
dispatch alone says nothing about the host's implementation of a read,
write or exit.

[Object.compiled_transfers](../x86/DirectX86/HostCall.lean) relates the
nonzero path to the Talos host invocation. Supply the resolved host
function and a readable vector representing the source arguments at
`RSI`. Each slot occupies eight bytes. For i32 and f32 the low 32 bits
matter. The relation preserves raw floating-point bits. At the callback,
the index in `RDX` selects the same declaration and host function. Talos
takes the same arguments in source order and resumes on return, trap or
throw. [The three file proofs](../x86/DirectX86/CallFiles.lean) instantiate
this rule at each linked command's three import stubs. The caller must
still establish the vector relation, and the native host must implement
the modeled operation.

### Budget checks in the executable

Run `make x86-budget-proofs` to check every defined function in the
multiply-add, polynomial, calls, select, copy and two running-sum
executables. [The file rule](../x86/DirectX86/BudgetFile.lean) uses
the recovered entries and the code symbol. It reads 38 bytes from
the start and 21 from the end of each function, including internal
helpers. Imports use the separate dispatch rule.

[Object.compiled_frames](../x86/DirectX86/FrameProof.lean) proves the
same frame properties for every defined function of every successfully
compiled object. The code reserves a size congruent to 8 modulo 16,
with space for all parameters, locals and results. The entry charge is
that size plus 24 bytes for the return address and saved registers, plus
eight bytes per live temporary in selected register code. The refund
uses the same charge, and the stack adjustments use the same size.
For example, multiply-add reserves 40 bytes and uses two temporary
words, for a charge of 80 bytes.

[The register proof](../x86/DirectX86/RuntimeProof.lean) uses this same
temporary bound in the Rattle execution rule.  The frame proof
checks the final stack and refund instructions against all portable
encodings, including the longer forms used for small frame sizes.

[Budget.guards](../x86/DirectX86/Budget.lean) starts at the first
instruction with an aligned, readable 64-bit budget at `RDI + 32` and
executable code in the low address range. No budget has yet been deducted
when either path below ends.

| Initial budget | Rattle execution |
| --- | --- |
| Smaller than the charge | Five instructions return status 4, popping a readable aligned return address. Memory is unchanged. |
| Equal to or larger than the charge | Three instructions transfer control to offset 17 with the charge in `RAX`. Memory is unchanged. |

#### Saving and restoring the caller's registers

[`FrameContract.saves`](../x86/DirectX86/FrameSave.lean) starts at byte
21 of the function, after the budget deduction. The two pushes save
`R12` and `R13`, preserve flags and leave the return address intact.
The rule assumes a mapped, aligned stack region and preserves all
surrounding executable bytes and other frame words.

[`FrameContract.returns`](../x86/DirectX86/FrameReturn.lean) starts five
bytes before the end of the function, after the budget refund and
stack adjustment. The two pops and near return restore `R13` and
`R12` in that order and jump to the low, readable return address.
`RAX`, flags and memory are unchanged. For the actual linked bytes,
apply `Budget.Guarded.saves` and `Budget.Guarded.returns` to a file's
budget proof.

`FrameEntry.resume` uses the saved words to recover the caller's
registers with `RSP` eight bytes above its value on entry. To compose
the rules, the intervening computation must preserve the three saved
words and restore the stack pointer to the saved `R13` slot.

[The adjustment rules](../x86/DirectX86/FrameAdjust.lean) execute the
two moves from `RDI` and `RSI` to `R12` and `R13`, then subtract the
checked frame size from `RSP`. The exit rule adds that size back.
Both preserve memory and allow the arithmetic flags to change.

[The budget instruction rules](../x86/DirectX86/FrameBudget.lean)
prove subtraction and addition on the aligned, readable and writable
word at offset 32. They handle both choices of repeating address
translation. They require a Rattle CPU profile that rules out persisting
new flags on a late store fault. The current restart rule assumes
unchanged saved registers.

#### Composing a call

[FrameContract.call](../x86/DirectX86/FrameCall.lean) applies when the
budget is sufficient. The caller supplies the frame layout proof, the CPU
policy above, and executable bytes, the instance budget and aligned
caller cells at separate addresses. The rule composes nine fetched
instructions at entry and five at exit with a proof of the middle
interval. A body that reaches the common exit after `n` instructions
returns to the original caller in `n + 14`. Its status in `RAX` survives
the return. The budget is restored, as are `R12`, `R13` and the caller's
stack pointer after popping the return address.

The middle interval starts at function offset 38 and ends 21 bytes
before the next function or the end of the text. The proof must cover
argument setup, the body, result handling and the jump to the exit.
The middle interval must preserve the charged budget and the three
saved words.  The insufficient-budget path uses `Budget.guards` directly.

## What the command file proofs establish

`make x86-command-proofs` builds the three Wasm modules, their objects,
and four executables, including [`sum-static`](#static-integer-sum).
It rechecks the file theorems on each run.  The proofs depend on the
[reader used during elaboration](trusted-base.md#wasmf-emitted-files-with-file-theorems)
to supply the files' bytes.  The first step identifies the module by
decoding each Wasm file and applies its source theorem.

| Wasm file | Behavioral conclusion and assumptions |
| --- | --- |
| [sum.wasm](../x86/DirectX86/SumFile.lean) | `wasm_stdout` proves eventual accepted exit and the cumulative decimal totals of the valid input prefix. It uses the stream host specification, input bounds, heap room and accepted exits of [the integer theorem](../Demos/RunningSum/Correct.lean). |
| [sumfp.wasm](../x86/DirectX86/SumFpFile.lean) | `wasm_stdout` proves eventual accepted exit and the exact sequential binary64 output of the valid prefix under [the stream, line and memory assumptions](../Demos/RunningSumFp/Correct.lean). `wasm_process` also relates each completed run to the process and its ordered host effects under the host assumptions. |
| [copy.wasm](../x86/DirectX86/CopyFile.lean) | `wasm_copy` proves the copy and exit status under the modeled Linux shim with sufficient allocation budget, successful reads and writes that make progress. |

Each `linked` theorem compares the relocatable object with its linked
Linux executable.  The [link proof](../x86/DirectX86/LinkProof.lean)
uses the [ELF64 reader](../LeanExe/Elf64.lean) shared with the
[register loop proofs](performance/registers.md#proofs-and-file-checks).
It checks byte equality for the code and descriptor at `lx_code` and
`lx_info` in file-backed read/execute and read-only load segments.
It requires an unstripped ELF with those symbols.  The proof ends
at the linked file, before the loader runs.

[The interface proof](../x86/DirectX86/CommandProof.lean) checks each
command’s Preview 1 import order and exported `_start` index against the
linked descriptor. It accounts for the variable-length active data
segments, the function table, the three import signatures and names,
and the nullary entry. Each `wired` theorem also compares the first 66
bytes at `lx_code` with the compiler’s three import stubs in order.
Each `dispatch` theorem applies the execution proof above to those
linked bytes for indices 0 (`fd_read`), 1 (`fd_write`) and 2 (`proc_exit`).
This argument works independently of the relocation address.

Each `files` theorem uses [Link.Artifacts](../x86/DirectX86/ObjectFile.lean)
to relate the Wasm file, object and executable. It recovers the text
and entry offsets from the object, then reruns the compiler's descriptor
and ELF writers. The kernel compares every other byte, including globals,
active data, signatures, imports, exports, alignment, symbols and section
headers. It also checks the resulting text and descriptor against the
linked symbols.

For an object smaller than 2⁶⁴ bytes,
[the section table proof](../x86/DirectX86/ElfTable.lean) reads the
offset of the section table at byte 40.  The first two section
headers after the null header give the position and size of the text and the descriptor.
[Preserved.payloads](../x86/DirectX86/ElfPayloads.lean) then recovers
both byte sequences in the linked executable from object equality
and preservation of the two sections.

For each command, `exact_object` states that ordinary
`Object.compileObject` on the Wasm file returns the entire relocatable
object on disk.  The image proofs check the generated text and all
function offsets, including those of the import stubs.

| Image proof | Text bytes | Function offsets | Guest stack bound in bytes |
| --- | ---: | ---: | ---: |
| [Integer sum](../x86/DirectX86/SumImage.lean) | 97,436 | 24 | 12,560 |
| [Binary64 sum](../x86/DirectX86/SumFpImage.lean) | 231,517 | 75 | 15,536 |
| [Copy](../x86/DirectX86/CopyImage.lean) | 23,278 | 11 | 880 |

The commands and the [state test](../x86/DirectX86/StateImage.lean)
use [equivalence of the two text representations](../x86/DirectX86/PackedLink.lean)
and [a separate kernel check per definition](../x86/DirectX86/PackedPass.lean).
For linking and checking each displacement, [the label table proof](../x86/DirectX86/PackedImage.lean)
replaces array indexing with extraction of a 64-bit digit.  The kernel
checks each digit's range and the equality with the original lookup.
It also checks the offset of every E8 byte against the running count.
Only an E8 at an instruction boundary requires the call-site check.
[The decoder proof](../x86/DirectX86/InstructionRows.lean) checks each
distinct instruction encoding and the positions of all its occurrences.
An instruction of length `n` contributes a one followed by `n - 1` zero
bits, in increasing order of byte offset.  The proof identifies the set
bits of the combined mask with the decoder's instruction starts.

[The generator](../x86/DirectX86/ImageCheck.lean) compares groups of
up to 1,024 instructions with consecutive ranges of ELF section 1.
`Row.checkText_bytes` proves that the groups cover the specified range
in order.  Applying `ByteArray.size` to the resulting equality and using
[`Disk.text_size`](../x86/DirectX86/ObjectFile.lean) gives the length
from the section header.  The boundary proof can use that length
without traversing the 231,517 bytes of the floating-point sum again.

### Linked guest calls

Each `guest` theorem establishes the signature of `_start` and relates
the parsed descriptor and the installed text to the source module.
[Guest.start](../x86/DirectX86/CommandStart.lean) gives the simulation
and the behavior at the caller's budget.  The caller can pass a null
argument vector.  The theorem requires an ABI allocation, a stack
reservation, and a host that implements the imports and can answer
each permitted request.

For each command the `stack` theorem bounds the live guest frames from
entry to `_start` through calls and loops.  The check descends up to
128 levels into the syntax of each definition.  [Guest.trap](../x86/DirectX86/CommandStart.lean)
takes that bound, a caller with enough mapped stack and budget, and a
Talos run ending in a trap.  It gives the linked entry, the same
ordered requests and final store, the trap reason, and a return with
the host's code for that reason.  For an accepted process exit,
`Guest.exit` identifies the reason as the host trap `exitTrap`.

The [integer](../x86/DirectX86/SumFile.lean) and
[binary64](../x86/DirectX86/SumFpFile.lean) theorems `guest_stdout`
relate the guest's return to the output bytes and exit status for
each input satisfying the stream and size hypotheses.  For
[copy](../x86/DirectX86/CopyFile.lean), `guest_copy` gives the copy
result when reads succeed and writes advance.  The theorem
`guest_steady` uses bounds on the reply to each read and write
instead of hypotheses on the final trace.  The host must implement
the imports and exclude Wasm exceptions on admitted calls.  The
dynamically linked commands rely on the C host to turn the return
into a process exit.
[The static sum](#static-integer-sum) uses the same integer object and
includes the linked host instructions in its proof.

## State across calls

[The state execution proof](../x86/DirectX86/StateRun.lean) takes the
offsets of `trap` and `touch` from entries 15 and 6 of the checked
image.  With a budget and mapped frame capacity of at least 48 bytes,
`observe77` proves the Talos and native results of two calls.  The
first takes a null vector, stores 77 in the counter, and returns
status 1 for `unreachable`.  The second adds zero and returns 77 in
its single result slot.  Both calls restore the budget.
[The caller between entries](../x86/DirectX86/StateRepeat.lean)
sets RIP, RSP, RDI, and RSI for the second call and reuses the returned
memory.  This models the caller's actions.  The proof assumes the ABI
state and code mapping at the first entry.

`counter_definitions` proves `DefinedCorrect` for both counter functions
at every prepared call with the required host and ABI state.  The
[simulation proof](../x86/DirectX86/StateSimulation.lean) quantifies
over the initial counter, the argument of `touch`, the stack budget,
and the interpreter fuel.

With 32 to 47 bytes the first call changes the counter and the second
returns status 4.  Below 32 bytes, `insufficient` proves status 4 and
preservation of the counter at the first entry.  The C test exercises all
three cases.

[Further state calls](../x86/DirectX86/StateExports.lean) start from
the linked descriptor and fresh storage.  [The source proof](../x86/DirectX86/StateReplay.lean)
uses the Talos stepper and the live frame charges in the linked text.
The load at offset 3 returns `0x032a01` after the second data segment
overwrites the middle byte.  For every i32 argument, `prefix` retains
88 before the three results of `mixed`.  Zero selects 111, 444, and
negative zero.  Every other input transfers 222, 333, and the binary64
NaN with bits `0x7ff8123456789abc` across two enclosing blocks.
The exported import `bits` returns two values at zero charge.  The
failing import returns status 33 through its caller.

For input `UINT64_MAX`, [the dispatcher proof](../x86/DirectX86/StateReentry.lean)
starts a second guest call to `afterHost` on the same instance before
answering the first request.  The two guest frames charge 48 bytes
each.  The proof requires a budget of at least 96 bytes and a mapped
stack with 128 bytes below the initial return address plus any extra
16-byte units the host reserves.  The nested call invokes the host
with zero and returns the binary32 results as integers `0x3f800000`
and 2.  The outer call returns `UINT64_MAX`.  The proof covers the
guest instructions, the nested stack and vector, and the host's ABI
actions.  The native test executes [the C dispatcher](../x86/state.c)
and checks the restoration of the caller's MXCSR.

## Checks

The [Makefile](../Makefile) has two separate suites.  `make check`
runs the root package's checks.  `make x86-check` builds and checks
the direct back end, including the tests in the table.  A focused
`make x86-rattle` checks the compiler proof and audits its axioms.
Targets that read linked files during elaboration rebuild the files
and check the corresponding theorems on each run.

Node.js runs the differential, command, and object-byte tests.  The
[WASI directory test](../x86/wasi.mjs) requires Linux `openat2` on the
machine executing the x86 binaries.  QEMU 8.2.2 user mode reports
unknown syscall 437 for that call, giving WASI error 52.  QEMU 10.2.1
passes the directory test.  The WASI and command tests accept the
path of a user-mode emulator in `X86_RUNNER`.  Other targets in
`x86-check` invoke x86 binaries directly and require the host to
support that execution.  For example, `make x86-wasi-check X86_RUNNER=qemu-x86_64`
runs the tests under QEMU, and `node x86/wasi.mjs build/x86/wasi`
repeats them directly on the same binaries.

| Target | Coverage |
| --- | --- |
| `x86-rattle`, `x86-object` | Checked Lean build, decoder and assembler tests, proof audit |
| `x86-madd-proof` | Complete compiler equality, register call through return and the low-budget rejection path |
| `x86-det-proof` | Complete compiler equality, all-input call through return and the low-budget rejection path |
| `x86-det-plus-proof` | Two-function compiler equality and an all-input caller with a live operand across an out-of-line call |
| `x86-rec-add-proof` | Prove and run a linked self-call with a live operand |
| `x86-gcd-proof` | Connect the library's GCD proof to the ordinary compiler and linked export for all unsigned 64-bit arguments |
| `x86-weighted-sum-proof` | Prove all prefixes of the linked weighted sum at the word interface |
| `x86-reset-sum-proof` | Prove all prefixes with a mixed-signature call in each arm |
| `x86-mixed-sum-proof` | Prove the linked i32 + i64 sum for arbitrary argument words, including high bits |
| `x86-max-plus-proof` | Prove the linked unsigned maximum and wrapping sum across a conditional and local assignment |
| `x86-loop-call-proof` | Prove the linked multiply-add loop with a native call on each iteration |
| `x86-double-det-proof` | Prove the linked caller across two native calls and reuse of the lower stack |
| `x86-checked-cases` | Nested native control flow and rejection of damaged branch and call windows |
| `x86-mul-loop-proof` | Linked multiply-add with an input-dependent native loop |
| `x86-score-proof` | Linked three-function export, nested source calls, unsigned branch and finite loop |
| `x86-word-sum-proof` | Repeated calls on an arbitrary stream of 64-bit words and native stdin/stdout checks |
| `x86-mutable-sum-proof` | Ordinary and verified object equality, mutable call and stream proofs, native stdin/stdout checks |
| `x86-installed-proofs` | Recover both ELF payloads and all function entries, then derive the linked call rules |
| `x86-pure-check` | Automatic proofs for every definition and byte equality for the two proof paths |
| `x86-verified-check` | All three verified call paths, the mutable production pass, the object call proof, byte comparisons, long bodies, arity limits, damaged code and unsupported private calls |
| `x86-window-proofs` | Direct call sequences, including the setup and status branch, in all three linked commands |
| `x86-slot-proofs` | General-stack i64 arithmetic on linked command intervals |
| `x86-record-proofs` | Record child address from the Wasm and linked files of all three commands |
| `x86-local-proofs` | Narrow the address to i32, reuse the loaded word and increment the index |
| `x86-load-proofs` | Compile and execute the 210-byte record read and check the load’s trap path |
| `x86-scalar-loop-proofs` | Execute the full linked slot loop when all remaining mask bits are clear |
| `x86-loop-compiler-proofs` | Recompile and link all 1,272 bytes of the loop in each command |
| `x86-null-loop-proofs` | Prove the complete scan for interleaved scalar fields and null references |
| `x86-store-proofs` | Check the pending-list store, fixup and bounds handler |
| `x86-ref-proofs` | Prove the scan for mixed fields including live children and recover its heap writes |
| `x86-counted-proofs` | Recompile and execute the initialized record block with compiler and source continuations |
| `x86-budget-proofs` | Linked entry checks across seven modules and host-call argument proofs for the three commands |
| `x86-scalars` | 13,565 edge cases against Talos and 124,928 seeded raw-bit comparisons with V8 across all 61 operations |
| `x86-state` | Multi-result branches, reentrant imports, exports, recursion, stack exhaustion, the 4 GiB memory boundary, globals, isolation and malformed inputs |
| `x86-state-proof` | Linked descriptor, overlapping data and results, imports, reentry, trap and counter calls, stack limits, and axiom audit |
| `x86-modules` | 2,033 comparisons with Lean across eight modules, 9,216 with Node’s Wasm engine across six of them, and array tests in a ninth module |
| `x86-module-proofs` | Recompilation of four named exports, linked function and body bytes, all-input register semantics and axiom audit |
| `x86-wasi-check` | Six LeanExe commands plus bounds, signature, descriptor and path checks |
| `x86-sum-proof`, `x86-copy-proof`, `x86-sumfp-proof` | File proofs and axiom walks for each command.  `x86-sum-proof` includes the static host and Linux process proofs. |
| `x86-command-proofs` | Combined file proofs and axiom walk for all four executables |
| `x86-commands-check` | 16 integer cases on `sum`, `sum-short`, and `sum-static`, 29 binary64 cases on `sumfp` and `sumfp-short`, interactive replies, read and write errors, and binary copy with normal and short transfers |
| `x86-functions` | All-input return proofs for four function files and their linked symbols, 538 native calls and a proof audit |
| `x86-examples` | Fixed-input ELF execution, file theorems and proof audits |

### Kernel replay

On a Ryzen 3 PRO 7330U, `make x86-check` took 75 minutes 44 seconds
at [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8).
All 37 axiom audits passed.  After that check and
[`make perf-registers`](performance/registers.md#proofs-and-file-checks),
a separate [kernel replay](../tests/verified/replay.py) covered all 963
`DirectX86` modules, `LeanExe.Elf64`, `LeanExe.FileNat`, and
`LeanExe.FileNat.Bytes`.  The combined [axiom audit](../tests/verified/AllAxioms.lean)
imported the same 966 modules and their dependencies.  It reached
157,071 constants from 100,300 project declarations and found only
`propext`, `Classical.choice`, and `Quot.sound`.

The original proof for [the binary64 sum object](../x86/DirectX86/SumFpObject.lean)
passed elaboration and exhausted the stack during replay.  With the
[new proof of the section length and contents](#what-the-command-file-proofs-establish),
the same object took 571 seconds to check and 476 seconds to replay
with the original 64 MiB stack.  The focused audit covered 8,556 project
declarations.  On a checked build, the following commands rebuild the
executable and its proofs, then replay and audit the object proof.

```sh
make x86-sumfp-proof
lake -d x86 env tests/verified/checked-env.sh uv run tests/verified/replay.py 1 DirectX86.SumFpObject
lake -d x86 env tests/verified/checked-env.sh lean -j1 --run tests/verified/AllAxioms.lean --only DirectX86.SumFpObject
```

## Running sums over parsed words

The C drivers in these examples parse each line and print the result.
The proofs cover the guest calls on the parsed words.  [The static
integer sum](#static-integer-sum) includes parsing and printing in its
process proof.

The [word-sum command](../x86/word-sum.c) puts the accumulator
and one new word in a two-word buffer.  The generated x86 function
overwrites the accumulator.  The C loop prints it, supplies the next
word and reuses the buffer.  Each line contains one unsigned decimal
64-bit integer.  Addition wraps modulo 2⁶⁴.

```sh
make x86-word-sum-proof
printf '12\n5\n20\n' | ./build/x86/word-sum/sum
```

The output is `12`, `17`, `37`, one per line.  The driver flushes each
reply before reading the next line.  A final line without a newline is
accepted.  A blank line, non-digit or value above 2⁶⁴−1 stops the
command with status 6 after any previous replies.
Input and output errors, including broken pipes, return status 7.

[WordSum.running_sum](../x86/DirectX86/WordSumFile.lean) covers arbitrary
finite sequences of words.  For a stream starting at zero, output number
`i`, counting from zero, is the sum of the first `i+1` inputs.  The proof
uses three results.

1.  [WordSum.certified](../x86/DirectX86/WordSumObject.lean) proves that
   `Object.compilePure` on the Wasm file yields this object.  The file proof
   checks both linked payloads.
2.  [WordSum.step](../x86/DirectX86/WordStream.lean) gives the Wasm
   semantics of the transition on any two inputs.  The installed
   execution theorem gives the corresponding Rattle call.  Uniqueness
   of the source result identifies the two returned words.
3.  [CorrectAt.stream](../x86/DirectX86/WordStream.lean) composes calls by
   induction on the input.  At each iteration the machine reaches a return
   state with the result in slot zero, the budget restored, and a proof for
   the remaining stream starting at that result.  The call count can grow
   with the input length.  Each call needs only its own frame and budget.

The stream theorem assumes that the driver supplies each next argument
vector and establishes the mapped-call conditions, including sufficient
budget.  It also provides a separate rule for a budget rejection.  The
theorem ends at the word interface.  [Native tests](../x86/word-sum.mjs)
check parsing, printing, and the C loop.  The [signed integer and
binary64 commands](#linux-commands) parse and format their data in Wasm.

### The mutable step

Run the same driver with a function that stores the sum into its first
parameter, then loads it back.

```sh
make x86-mutable-sum-proof
printf '1\n2\n18446744073709551615\n' | ./build/x86/mutable-sum/sum
```

The replies are `1`, `3` and `2`.  [The Wasm body](../x86/DirectX86/MutableSum.lean)
forces the general stack path.  [MutableSum.outside and certified](../x86/DirectX86/MutableSumObject.lean)
prove that the expression-only mode cannot return this object and
that both ordinary compilation and `compileVerified` produce it exactly.
[MutableSum.running_sum](../x86/DirectX86/MutableSumFile.lean) uses the
automatic theorem for all definitions.  For an independent derivation of
the same installed call see `MutableSum.installed`.  It composes the
[five instruction rules](../x86/DirectX86/MutableFlow.lean) directly,
including the assignment and subsequent read of slot zero.  Both proofs
use the same 12-instruction x86 body, frame and return convention.
The host assumptions above also apply here.

### Weighted running total

Each line contains two unsigned decimal 64-bit words separated by one
space.  For each pair `count value`, the compiled function adds `value` to
the running total `count` times.  The [driver](../x86/weighted-sum.c) starts
at zero and prints the new total modulo 2⁶⁴.  A zero count repeats the last
total.  Execution time grows with the count, including for a zero value.

```sh
make x86-weighted-sum-proof
printf '3 4\n0 99\n2 5\n' | ./build/x86/loop-call/weighted
```

This prints `12`, `12`, `22` on successive lines.
[Weighted.running_sum](../x86/DirectX86/WeightedFile.lean) checks the new
executable against the same object as [loopCall](../x86/DirectX86/LoopCallRoute.lean).
It covers any initial total and any finite list of parsed pairs.  The
[stream rule](../x86/DirectX86/ControlStream.lean) takes a Wasm result for
each row and an installed implementation from the compiler theorem.  It
gives a native call for each row under its own mapping, stack and budget
conditions.  A normal return supplies the updated slot, the preserved
caller state and the rule for the rest of the input.  The list of returned
words has exactly one entry per row.  Each entry equals the fold over the
corresponding input prefix with step `s + count * value`.

The theorem covers calls to the compiled loop and its nested function.
The C code supplies the argument vectors and handles decimal input, output
and errors.  The native tests exercise this part of the command.  They
include an interactive pipe, an unterminated final line, broken output,
malformed input, overflow and 8,192 prefix comparisons.

### A resettable sum with a native call in each arm

```sh
make x86-reset-sum-proof
printf '0 7\n0 9\n1 12\n0 1\n' | build/x86/reset-sum/reset
```

The output is `7`, `16`, `12`, and `13`, one result per line.  A row is
a flag, one space, and an unsigned decimal value up to 2⁶⁴−1.  Flag
`0` adds to the previous sum.  Flag `1` clears the sum before adding.
The sum wraps modulo 2³².  The driver starts at zero and flushes each reply.

The [public function](../x86/DirectX86/ResetSum.lean) has type
`(i32, i64, i32) → i32`.  It branches on the flag.  Both arms call the
private `(i32, i64) → i32` helper, passing either zero or the previous
sum.  In the checked object the public entry is at byte 206 and the
calls at bytes 368 and 431 both target byte zero.

[ResetSum.running_sum](../x86/DirectX86/ResetSumFile.lean) combines the
[source and object equalities](../x86/DirectX86/ResetSumObject.lean),
linked code and metadata, entry budget rejection and successful calls.
For any initial word and list of parsed rows, each output equals a fold
over exactly that prefix of rows.  A caller must supply the mapped frame,
stack reservation and budget for each invocation.  The
[driver](../x86/pair-sum.h) parses and prints numbers.  Its C operations
and OS I/O are outside this theorem.  The native checks cover interactive
input, invalid flags, overflow, short streams and output failures.

## Specializing word functions

The two additional drivers below expose the smaller translations whose
execution is proved. The module compiler also [selects these register
bodies](../x86/DirectX86/SelectBody.lean) for eligible functions, after
checking their structured instructions. It limits source size and inlining
to bound duplication. Other functions use the general translation.

### A function with runtime arguments

After `make x86-functions`, generate the sum-of-squares function separately.

```sh
lake -d x86 env lean -j1 --run x86/Function.lean build/x86/sumSq.wasm sumSq build/x86/example.bin
objdump -D -b binary -m i386:x86-64 build/x86/example.bin
```

The [command](../x86/Function.lean) writes raw instructions ending in
`ret`. Use the [assembly wrapper](../x86/functions.S) to include the bytes
in an executable section with a function symbol. The caller supplies
64-bit arguments in `RDI`, `RSI` and `RDX` in order. The result is in `RAX`.
The generated code uses `RCX` and `R8` as temporaries and the stack for
intermediate values. It requires enough writable stack space.

### A standalone Linux program

After `make x86-examples`, run the [ELF command](../x86/Emit.lean) with an input
path, an export name, an output path and one unsigned decimal word per
parameter.

```sh
lake -d x86 env lean -j1 --run x86/Emit.lean build/x86/poly.wasm poly build/x86/example.elf 1 2 3
./build/x86/example.elf
```

This prints `4`, the value of `1 * 2 + 3 * 3 - 7`. With the three arguments
set to zero the result is the word 18446744073709551609, printed as `-7`.

### Wasm accepted by the two specialization drivers

Both commands use LeanExe's Wasm decoder and select a function by export
name. The module must have no function imports. The selected function
must take only i64 parameters and return one i64. Translation checks the
function and any inlined callees. It skips unrelated functions and does
not run module initialization. This is not a general Wasm validator.

* [Arithmetic](../x86/DirectX86/Lower.lean) accepts parameter reads, i64
  constants, addition, subtraction and multiplication. The head of the
  operand stack supplies the right operand of subtraction.
* [Direct calls](../x86/DirectX86/Inline.lean) can occur in an arithmetic
  body. Each callee must itself be call-free arithmetic. The pass substitutes
  the argument expressions, which can duplicate work. It rejects recursion,
  missing callees and stack underflow.
* [Decisions](../x86/DirectX86/Decision.lean) recognize the nested unsigned
  comparisons and scratch locals that LeanExe emits when choosing among
  word parameters. [The borrow-bit test](../x86/DirectX86/Select.lean)
  handles values on opposite sides of 2⁶³. A test and conditional jump
  select a register value after both alternatives have been evaluated.
  This relies on each alternative being pure and total.

The register selector also tries [symbolic lowering](../x86/DirectX86/Structured.lean)
for import-free word functions with control instructions. It allows
nested inlining, mutable locals, branches, returns and loops that finish
during translation. The initial depth is 64. The work allowance is 4,096
instructions, divided between arms of a symbolic branch, and the output
may contain at most 4,096 tree nodes. The module compiler also applies
[smallBody](../x86/DirectX86/SelectBody.lean) before trying this selector.
When no tree is selected the module compiler uses its ordinary stack pass.

## Examples and proof boundaries

| Lean function | What the example exercises | Shared cases | Static proof |
| --- | --- | ---: | --- |
| [Poly.poly](../Verified/Examples/Poly.lean) | Wrapping arithmetic | 184 | [PolyProof](../x86/DirectX86/PolyProof.lean) |
| [Calls.sq](../Verified/Examples/Calls.lean) | Reuse of a parameter | 15 | [Square](../x86/DirectX86/Square.lean) |
| [Calls.sumSq](../Verified/Examples/Calls.lean) | Two calls with a live stack value | 171 | [SumSq](../x86/DirectX86/SumSq.lean) |
| [Select.clamp](../Verified/Examples/Select.lean) | Two nested unsigned comparisons | 168 | [Clamp](../x86/DirectX86/Clamp.lean) |

Both native tests use the [shared cases](../Verified/Examples/WordCases.lean).
The ELF tests also cover the signed minimum and keep the zero-input Poly
executable for the file check. They require an exact decimal line, no
stderr and zero exit status.

Each proof reuses the generated `compiled.f.pure` theorem about the original
Lean function. The [composition lemma](../x86/DirectX86/Composition.lean)
chooses a common fuel for that theorem and a successful simulation in Talos.
The same run must return the same word. Arithmetic needs positive fuel,
[direct calls](../x86/DirectX86/InlineRun.lean) need at least two units,
and [decisions](../x86/DirectX86/BranchProof.lean) need one more unit than
their depth. All three simulations preserve the store.

### Runtime functions

The four [runtime theorems](../x86/DirectX86/RuntimeExamples.lean) each
give one emitted function for all values of its arguments.
[Runtime.fromWasm_correct](../x86/DirectX86/RuntimeCorrect.lean) relates
the decoded export, body bytes, Talos result and Rattle continuation proof.
[The instruction proof](../x86/DirectX86/RuntimeProof.lean) establishes
the result in `RAX`, restoration of the stack and preservation of all
general-purpose registers except `RAX`, `RCX` and `R8`. It assumes the code
and stack layout of Rattle’s `Ends` and a verified continuation.
[The encoding proof](../x86/DirectX86/RuntimeCode.lean) covers the bytes
through `0xc3`. [The return rule](../x86/DirectX86/Return.lean) proves
that a near return reads the caller’s address at the top of the modeled
stack and resumes a verified continuation in the same file. The caller
must provide that address, the required stack space and Rattle’s ordinary
user-mode settings. The rule does not verify an arbitrary C caller.

`Native.selected_correct` in that file connects each selected module body
to the standalone bytes preceding the final `ret` and to the Talos result.
The four runtime theorems prove selection on the corresponding source
modules. [The file theorems](../x86/DirectX86/FunctionFiles.lean) identify
the actual Wasm input, standalone binary and corresponding function
symbol of the linked `functions` executable. Each theorem fixes one
instruction sequence, including the return, for all input words. The
calling assumptions still apply.

For the multi-function executables, run `make x86-module-proofs`.
[The module file proofs](../x86/DirectX86/ModuleFiles.lean) read the Wasm,
object and linked executable. They use the export name, index, scalar
signature and adjacent function offsets in the linked descriptor to
isolate the whole function. Lean recompiles that function in isolation
and checks all its bytes, including its frame, result copy and exit paths.
The proof locates the inner register code by the length of the prologue
and parameter loads. A second copy elsewhere cannot satisfy this check.

The all-input `Computes` theorem applies to the inner sequence with its
arguments in registers and the modeled stack and continuation. These four file proofs
check isolated functions. Applying the [complete call theorem](#verified-calls-on-the-register-path)
requires an equality for the whole compiler image. The C runtime remains
outside the execution proof.
[The independent byte comparison](../x86/check-bodies.mjs) checks the
same register bodies in the relocatable objects.

### Static executables

The static examples each prove `total` and `correct`. For every tuple of
arguments, emission succeeds and the resulting process prints the source
word. The [size proof](../x86/DirectX86/Size.lean) bounds each instruction
by 15 bytes even when the immediate values are symbolic.
[The command theorem](../x86/DirectX86/DriverProof.lean) covers any
successful translation of Wasm bytes. For Poly at zero,
[the file theorem](../x86/DirectX86/PolyFile.lean) connects the actual
`build/x86/poly.wasm` and `build/x86/poly.elf` to the translation and
the output `-7` followed by a newline. [The other file theorems](../x86/DirectX86/ChoiceFiles.lean)
cover `sq 7`, `sumSq 3 4` and `clamp 7 2 6`. They prove that the ELF files
print `49`, `25` and `6` respectively, each followed by a newline.
The targets recheck the files on every run.

Rattle's [Ready and PrintsWhenRun](https://github.com/jsmorph/rattle/blob/5d183d901ed6d3ff197fd88c2165311472d484e1/x86-model/x86-demo/X86Demo/Compiler.lean)
require valid host settings and launch parameters, permission for `write`
and `exit_group`, an open descriptor 1, reliable writes and a world that
takes no other actions. In the model, every fair run from a permitted
start prints exactly the specified bytes and exits with status zero.
Applicability to real hardware and Linux depends on the models' accuracy.

The [fork](https://github.com/jsmorph/rattle/tree/leanexe) carries a
[Lean 4.36 compatibility change](https://github.com/jsmorph/rattle/commit/aef4853cb4d0c8f4a665911cc50f1ba336f5dff6)
and the [proved conditional selection](https://github.com/jsmorph/rattle/commit/5d183d901ed6d3ff197fd88c2165311472d484e1).
