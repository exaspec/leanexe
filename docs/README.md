# Documentation

These documents describe leanexe's design, its verified compiler and back ends, and what each artifact's theorem trusts.  [The repository's README](../README.md) gives the overview, and [the algorithm index](../index.md) lists the library's functions with their forms and theorems.

## Design

| Document | Content |
|---|---|
| [Design](design.md) | The package's layout (`Verified`, `LeanExe`, `Library`, `Demos`, `Examples`), the components, what is proved and what is tested, the design decisions, floating point, GPU kernels, the scope of the theorems, open work, and the commands |
| [Development plan](review2.md) | Work on test coverage, floating-point behavior and budgeted certificates |
| [Performance plan](performance.md) | Measurements, comparisons with C and Rust, and experiments for Wasm, native code, embedded devices, and GPUs |
| [Trusted base](trusted-base.md) | For each kind of artifact (WebAssembly modules, emitted files, WASI modules, C, direct x86-64 objects and executables, bare-metal images, AArch64 Images and Linux executables, Cortex-M7 images, WGSL and PTX kernels), what its theorem depends on without proof, how each item is checked, and where it is stated |

## Compiler

| Document | Content |
|---|---|
| [Verified Compiler Manual](verified-manual.md) | The compiler's one theorem for every program, the `implements` and `trapFree` theorems, the pure dialect, `verified_compile` and its generated theorems, allocation and depth bounds, the Wasmtime and WebGPU hosts, testing, examples, and builds |
| [Verified Wasm instruction optimization](../LeanExe/Optimization/README.md) | Rewrites on compiled modules, [file proofs and proof transfer](verified-manual.md#optimized-wasm), and [corpus results](../LeanExe/Optimization/corpus.md) at O0, O1, O2, O3, and Os |
| [Private optimization VKBs for Wasm](performance/optimization-vkb.md) | A worked example of choosing an edit privately and checking the exact Wasm bytes and source specifications in the public checkout |
| [Verified WASI Manual](wasi.md) | `verified_compile_wasi`: Lean actions compiled to WebAssembly modules that import WASI Preview 1, with proofs that relate the exports' runs to the actions and their ordered I/O effects |
| [Verified compiler: WASI Preview 1 design](verified-wasi-design.md) | The design behind the WASI manual: the pinned WASI specification, the Lean API, packed memory and the ABI, the observable semantics and host assumptions, and the module construction and its proofs |

## Native and bare-metal code

| Document | Content |
|---|---|
| [LeanExe Wasm-to-C translator: design and plan](native-translator.md) | The translation of a verified module to a subset of CompCert's C, with a proof that the C program computes what the module computes, so that CompCert compiles it to x86-64 or AArch64 |
| [Direct x86-64 code from LeanExe](direct-x86.md) | Building Linux commands and calling exports, the Talos-to-Rattle compiler proof, and the scope of the linked file proofs.  The [recovery record](direct-x86-handoff.md) tracks the original gaps and their resolution. |
| [LeanExe native code on bare metal: design and plan](native-bare-metal.md) | The translated C program run without an operating system: a startup routine, a generated `main`, outputs through the UART, and the program-level theorem |
| [The AArch64 bare-metal path](a64-bare-metal.md) | Lean functions compiled to AArch64 machine code that runs on QEMU's `virt` machine under emulation and KVM, with theorems from the boot machine's model to the bytes written to the UART, and the Linux target |
| [Optional AArch64 optimization with NoCompiler](nocompiler.md) | A runnable Lean example, measurements of register reuse and shorter constant loads, and the proposed package’s image proofs |
| [The Cortex-M7 back end](m7-bare-metal.md) | Step functions compiled to Thumb-2 for the STM32F767ZI on a NUCLEO-F767ZI board, with no C compiler, assembler, or linker, and theorems from reset through the reactive loop |

## Figures

| File | Content |
|---|---|
| [Toolchain summary](toolchain-summary.png) ([source](toolchain-summary.mmd)) | The source dialect, the two compile commands, the optional Wasm optimizer, the back ends, and the platforms |
| [Toolchain](toolchain.png) ([source](toolchain.mmd)) | The [detailed overview](../README.md#overview) includes the dialect's types and constructs and the theorems for each output |
