# Builds and tests the repository on the machine where it runs.
#   make build   builds the libraries, the executables, and the modules that the tests import
#   make check   builds, then runs every test
#   make NAME    runs the test NAME on the built tree
# Needs Lean through elan and a git checkout, since the build and the layout and link checks list
# the repository's files through git.  The comment above a test names what else it needs.
SHELL := bash
.SHELLFLAGS := -eu -o pipefail -c
LEAN := lake env lean -j1
BIN := .lake/build/bin
COMPCERT := $(or $(CCOMP),ccomp) $(if $(CCOMP_STDLIB),-stdlib $(CCOMP_STDLIB))

# The lines that native Lean writes for the reads and insertions past the end of an array that the
# case programs make on purpose.
PANICS := -e 'Error: index out of bounds' -e 'backtrace:' -e '.*\[0x[0-9a-f]*\]' \
  -e 'PANIC at Array.insertIdx! Init.Data.Array.Basic:[0-9]*:[0-9]*: invalid index'

ISLA := $(basename $(notdir $(wildcard tests/TestSupport/A64/Isla/*.lean)))
M7ISLA := $(basename $(notdir $(wildcard tests/TestSupport/M7/Isla/*.lean)))
RV32ISLA := $(basename $(notdir $(wildcard tests/TestSupport/RV32/Isla/*.lean)))

# The libraries, the executables, Talos's test runner testsuite, the package's modules that any Lean
# file imports, and the Wasmtime and WebGPU hosts.  -R elaborates the configuration again, so that a fast build's configuration does
# not stay in use, and each lean process that the build starts runs one thread.  bash lists the
# imported modules when it runs the recipe, since make passes the recipe to bash as one argument,
# which Linux limits to 32 pages, 128 KiB with 4 KiB pages.
EXES := $(shell sed -n -E 's/^lean_exe («([^»]+)»|([A-Za-z0-9_.-]+)).*/\2\3/p' lakefile.lean)
build: build/tools/leanexe-wasmtime-host build/tools/leanexe-webgpu-host
	imports=$$(git grep -h -o -E '^(public )?(meta )?import (all )?(LeanExe|Verified|Examples|Library|Demos|TestSupport)(\.[A-Za-z0-9_.]+)?$$' \
	  -- '*.lean' | awk '{ print $$NF }' | sort -u); \
	lake -R -K leanThreads=1 build LeanExe Examples Library Demos TestSupport Verified $(EXES) testsuite $$imports \
	  $(AXIOM_MODULES)

# The tests of make check, the longest first, since make -j starts them in this order.
CHECK = kalman runner-check float-bits burgers-benchmark clightn references bignum axioms emit file-theorems cases accuracy float64-check verified-checks drone gpt \
  module-cases chunks errorfree floatkeys linerating sgp4 regex polynomial linalginflated linalginflatedaffine linalginflatedmatmul linalginflatedmidrad linalgtanhnet crown heat burgers ks trajectory positivity lineratingforecast fft spectral fourierlayer fno cells \
  jets forms relax linalginterval poisson poisson2 poissonnet poissonfno poissoncmp poissonlearned helmholtz conjunction talos script-host \
  slew-edges isla m7-isla rv32-isla running-sum running-sumfp pump \
  wasi-process orderbook native-verified native-aligned-verified \
  native-aligned native-run native-bytes native-clight clight-rocq $(BAREMETAL:%=baremetal-%) bignum-calc-bare \
  bignum-calc-image baremetal-verified m7-qemu m7-board wasi-checks wasi-bytes mem-literals mem-closed mem-arm mem-lines mem-lengths mem-opt $(LINUX:%=linux-%) linux-a64-wasi-clocks \
  $(WASI:%=wasi-%) wasi-host random-histogram random-choice manifest-check opt-smoke grouped-locals bignum-native wgsl ptx gpt32-wasm \
  gpt32-swiftshader gpt32-llvmpipe gpt32-cuda layout doc-links vkb rocq elementary integration fouriercoeff fftbridge fourierlift fourierfunctional \
  linalgcontraction linalgaffine gausslegendre simpson integration-adaptive linalgchannel linalgchannel32 linalgchannel32host
check: build
	$(MAKE) $(CHECK)

# The busy processes or threads that one test may use, 1 unless set, so that make -j N check keeps
# about N busy: float64-check, errorfree, polynomial, elementary, burgers, cells, crown, fftbridge,
# fno, forms, fourierlayer, fouriercoeff, fourierfunctional, fourierlift, gausslegendre, heat, helmholtz, integration,
# integration-adaptive, jets, ks, linalgaffine, linalgchannel, linalgcontraction, linalginflated,
# linalginflatedaffine, linalginflatedmatmul, linalginflatedmidrad, linalginterval, poisson,
# poisson2, poissoncmp, poissonfno, poissonlearned, poissonnet, relax, and simpson run WORKERS calls of the Wasmtime host at a
# time, linerating runs WORKERS of the
# console's test files at a time, and with WORKERS at 1 the Wasmtime host compiles each module on
# one thread.  make errorfree WORKERS=6 runs one test with six workers.
WORKERS := 1
export LEANEXE_HOST_PARALLEL_COMPILATION := $(if $(filter 1,$(WORKERS)),0,1)

# Every declaration that the libraries reach, and that the modules below reach, which the libraries'
# roots do not import, uses only propext, Classical.choice, and Quot.sound.
AXIOM_MODULES := Demos.Attitude.Verified Demos.Attitude.QCall Demos.Avoidance.Soundness \
  Demos.Avoidance.Call Demos.Conjunction.Verified Demos.Conjunction.AccuracyCall \
  Demos.Conjunction.AdaptiveCall Demos.Energy.GatewayRun Demos.Events.Soundness Demos.Events.Call \
  Demos.Frames.Call Demos.Gate.Call Demos.Gate.GateCall Demos.Gate.AssignmentCall \
  Demos.Geolocation.Call Demos.Orbit.GibbsVerified Demos.Orbit.LambertVerified \
  Demos.PassiveSafety.Call Demos.Screening.Call Demos.Sgp4.Verified Demos.Sgp4.BoxVerified \
  Demos.Sgp4.BoxMaster Demos.Sgp4.OmmVerified Demos.Sgp4.OmmMaster Verified.Examples.WasiSysNested \
  Verified.Examples.WasiSysPrestat Verified.Examples.WasiSysRecords Verified.Examples.WasiSysInputs \
  Verified.Examples.Lines.Choice Verified.Examples.Lines.Histogram Verified.Examples.MemoryLoop Verified.Memory.Correct \
  Verified.Examples.Lines.Optimize Verified.Memory.Optimized Verified.Memory.Master LeanExe.Encoding.GroupedSize \
  TestSupport.ArtifactAudit TestSupport.TranslationFile TestSupport.TranslationChain TestSupport.WordSession \
  TestSupport.TranslationBatches \
  TestSupport.TranslationTrials TestSupport.FftRoundtrip TestSupport.FftPartitions TestSupport.FftVector.Pair \
  TestSupport.RegisterLoop.A64 TestSupport.RegisterLoop.ArmCompiled TestSupport.RegisterLoop.Batch \
  TestSupport.FftVector.Single TestSupport.FftVector.Prepare \
  TestSupport.FftExtended.PlanRound TestSupport.FftExtended.RealAccuracy TestSupport.FftExtended.AxesInverse \
  TestSupport.FftExtended.GeneralAccuracy TestSupport.FftDevice.File TestSupport.FftDevice.RadixFile \
  TestSupport.Numerical.Inputs TestSupport.Numerical.Guard TestSupport.Numerical.ReuseFiles \
  TestSupport.Numerical.Limits
verification-record:
	uv run tests/verified/record.py

checked-imports:
	lake env tests/verified/checked-env.sh
axioms:
	lake env tests/verified/checked-env.sh lean -j1 --run tests/verified/AllAxioms.lean --full $(AXIOM_MODULES)

axioms-modules:
	lake env tests/verified/checked-env.sh lean -j1 --run tests/verified/AllAxioms.lean --only $(AUDIT_MODULES)

# A separate, same-kernel replay of the repository's built declarations.
replay: build
	$(MAKE) replay-modules REPLAY_MODULES=
replay-modules:
	lake env tests/verified/checked-env.sh uv run tests/verified/replay.py $(WORKERS) $(REPLAY_MODULES)

# The registered modules of tests/verified/modules.txt, written as WebAssembly by tools/Emit.lean,
# which checks that the bytes decode to the module, and validated by wasm-tools.
VERIFIED := $(shell cut -d: -f3 tests/verified/modules.txt)
emit: $(VERIFIED:%=emit-%)
$(VERIFIED:%=emit-%): emit-%:
	mkdir -p build/verified
	$(LEAN) --run tools/Emit.lean $$(awk -F: '$$3 == "$*" { print $$1, $$2 }' tests/verified/modules.txt) build/verified/$*.wasm
	wasm-tools validate build/verified/$*.wasm

# Optimized variants are peers of the canonical files. Every name comes
# from modules.txt, including modules without a reflected byte theorem.
OPT ?= 2
OPT_LEVEL := O$(OPT)
GROUP_LOCALS ?= 0
OPT_FORMAT := $(if $(filter 1,$(GROUP_LOCALS)),--group-locals)
OPT_TOOL := $(strip node tools/optimized.mjs $(OPT_FORMAT))
OPT_ARGS := $(strip $(OPT_FORMAT) $(OPT_LEVEL))
OPT_DIR := build/$(if $(OPT_FORMAT),grouped,optimized)/$(OPT_LEVEL)
.PHONY: emit-opt opt-report file-theorems-opt opt-imports \
  $(VERIFIED:%=emit-opt-%) $(VERIFIED:%=file-opt-%) $(VERIFIED:%=verify-opt-%)
opt-imports: checked-imports
	@case "$(GROUP_LOCALS)" in 0|1) ;; *) echo 'Expected GROUP_LOCALS=0 or 1' >&2; exit 2;; esac
	@case "$(OPT_LEVEL)" in O0|O1|O2|O3|Os|Oruntime) ;; *) echo 'Expected OPT=0, 1, 2, 3, s or runtime' >&2; exit 2;; esac

emit-opt: $(VERIFIED:%=emit-opt-%)
$(VERIFIED:%=emit-opt-%): emit-opt-%: opt-imports emit-%
	$(OPT_TOOL) emit $(OPT_LEVEL) $*

opt-report: emit-opt
	$(OPT_TOOL) report $(OPT_LEVEL)

# verify-opt-NAME checks an existing artifact without re-emitting it.
file-theorems-opt: $(VERIFIED:%=file-opt-%)
$(VERIFIED:%=file-opt-%): file-opt-%: emit-opt-%
	$(OPT_TOOL) verify $(OPT_LEVEL) $*
$(VERIFIED:%=verify-opt-%): verify-opt-%: opt-imports
	$(OPT_TOOL) verify $(OPT_LEVEL) $*

# After file-theorems-opt.  Replay each generated proof and audit the same object.
.PHONY: opt-replay $(VERIFIED:%=opt-replay-%)
opt-replay: $(VERIFIED:%=opt-replay-%)
$(VERIFIED:%=opt-replay-%): opt-replay-%: opt-imports
	$(OPT_TOOL) replay $(OPT_LEVEL) $*

# The file theorems of tests/verified/numerics.txt: each file module proves that the written file
# holds its module's bytes, with only the three standard axioms.
FILES := $(shell cut -d: -f1 tests/verified/numerics.txt)
file-theorems: $(FILES:%=file-%)
$(FILES:%=file-%): file-%: checked-imports emit-%
	tests/axioms.sh $$(awk -F: '$$1 == "$*" { print $$3 }' tests/verified/numerics.txt)

# The case lines of the registered modules, build/verified/cases.txt, from verified-cases and the
# programs of tests/verified/case-generators.txt, which print the cases of the modules that
# verified-cases does not import, whose native Lean may write only the lines of PANICS, with each line NAME|EXPORT|TARGET|TARGET_EXPORT
# of tests/verified/library-cases.txt adding the cases of EXPORT of NAME for TARGET_EXPORT of
# TARGET; and the module cases of euler and of shapes, build/module-cases.txt.
CASES := verified-cases $(shell cut -d: -f2 tests/verified/case-generators.txt | uniq)
# The generator of module $1's cases, and the generators of $1 and of the modules whose cases
# tests/verified/library-cases.txt copies to $1.
case-generator = $(or $(shell awk -F: '$$1 == "$1" { print $$2; exit }' tests/verified/case-generators.txt),verified-cases)
case-generators = $(sort $(foreach m,$1 $(shell awk -F'|' '$$3 == "$1" { print $$1 }' tests/verified/library-cases.txt),$(call case-generator,$m)))
# The case lines of the generators $1 in $2.txt, after a check that each is built.
case-lines-of = for e in $1; do test -x $(BIN)/$$e || { echo "$(BIN)/$$e is not built" >&2; exit 1; }; done; \
  mkdir -p build/verified; \
  for e in $1; do $(BIN)/$$e || exit 1; done 2>$2.err | \
  awk -F'|' 'NR == FNR { k[NR] = $$1 FS $$2; v[NR] = $$3 FS $$4; next } { print; for (i in k) if (k[i] == $$1 FS $$2) { s = $$0; sub(/^[^|]*[|][^|]*/, v[i], s); print s } }' \
    tests/verified/library-cases.txt - >$2.txt; \
  ! grep -v -x $(PANICS) $2.err
case-lines:
	$(call case-lines-of,$(CASES),build/verified/cases)
$(patsubst %,case-lines-%,$(filter-out floats floats32,$(VERIFIED))): case-lines-%:
	$(call case-lines-of,$(call case-generators,$*),build/verified/cases-$*)
# Run the same generator that verified-cases calls without building unrelated examples.
case-lines-floats case-lines-floats32: case-lines-%:
	mkdir -p build/verified
	$(LEAN) --run tests/verified/FloatCases.lean >build/verified/cases-$*.txt 2>build/verified/cases-$*.err
	! grep -v -x $(PANICS) build/verified/cases-$*.err
module-case-lines:
	$(LEAN) --run tests/TestSupport/Native/ModuleCases.lean >build/module-cases.txt 2>build/module-cases.err
	! grep -v -x $(PANICS) build/module-cases.err

# The cases of the registered modules in Wasmtime against native Lean, every module but those of
# tests/verified/no-cases.txt with cases; cases-NAME runs those of one module.  Need uv and the
# Wasmtime host.
cases: emit case-lines
	uv run tests/verified/cases.py --precompile --complete --report build/verified/results.json <build/verified/cases.txt
	node tests/verified/coverage.mjs
cases-euler cases-sums: module-cases
cases-gpt: gpt
cases-linerating: linerating
$(patsubst %,cases-%,$(filter-out gpt euler sums linerating,$(VERIFIED))): cases-%: emit-% case-lines-%
	awk -F'|' '$$1 == "$*"' build/verified/cases-$*.txt | uv run tests/verified/cases.py --precompile

# Sums has both shared cases and the separate Shape suite.
OPT_CASES := $(filter-out euler gpt linerating,$(VERIFIED))
OPT_HOST := build/tools/leanexe-wasmtime-host
.PHONY: cases-opt $(VERIFIED:%=cases-opt-%) opt-check $(VERIFIED:%=opt-check-%)
.PHONY: module-cases-opt-euler module-cases-opt-sums
cases-opt: emit-opt case-lines $(OPT_HOST) module-cases-opt-euler module-cases-opt-sums cases-opt-gpt cases-opt-linerating
	uv run tests/verified/cases.py --wasm-dir $(OPT_DIR) --precompile --complete --counters \
	  --report $(OPT_DIR)/results.json <build/verified/cases.txt
	node tests/verified/coverage.mjs $(OPT_DIR)

$(OPT_CASES:%=cases-opt-%): cases-opt-%: emit-opt-% case-lines-% $(OPT_HOST)
	awk -F'|' '$$1 == "$*"' build/verified/cases-$*.txt | \
	  uv run tests/verified/cases.py --wasm-dir $(OPT_DIR) --precompile

cases-opt-euler: module-cases-opt-euler
cases-opt-sums: module-cases-opt-sums
module-cases-opt-euler module-cases-opt-sums: module-cases-opt-%: emit-opt-% module-case-lines $(OPT_HOST)
	sed -n 's/^$(if $(filter sums,$*),shapes,euler)|//p' build/module-cases.txt | \
	  tests/verified/calls.sh --counters $(OPT_DIR)/$*.stats $(OPT_HOST) call-stats $(OPT_DIR)/$*.wasm
cases-opt-gpt: emit-opt-gpt $(OPT_HOST)
	$(LEAN) --run tests/gpt/Cases.lean 2>$(OPT_DIR)/gpt.err | \
	  tests/verified/calls.sh --counters $(OPT_DIR)/gpt.stats $(OPT_HOST) call-stats $(OPT_DIR)/gpt.wasm
	! grep -v -x $(PANICS) $(OPT_DIR)/gpt.err
	tests/gpt/sessions.sh $(OPT_DIR)/gpt.wasm $(OPT_DIR)/gpt.sessions
cases-opt-linerating: emit-opt-linerating $(OPT_HOST)
	uv run tests/linerating/linerating.py --module $(OPT_DIR)/linerating.wasm cases --random 500 \
	  --counters $(OPT_DIR)/linerating.stats

opt-check: opt-report cases-opt file-theorems-opt
	$(LEAN) --run tests/verified/OptimizedEntries.lean $(OPT_DIR)
	uv run tests/verified/optimized_report.py $(OPT_ARGS)
$(VERIFIED:%=opt-check-%): opt-check-%: file-opt-% cases-opt-%

# On a checked build, verify the four public examples against their O3 inputs.
TRANSLATION_INPUTS := libwordreductions folds fold
TRANSLATION_RULES := TestSupport.ArtifactAudit TestSupport.Translation TestSupport.Scale
TRANSLATION_IMPORTS := $(TRANSLATION_RULES) \
  TestSupport.WordSession TestSupport.Batch TestSupport.TranslationBatches
.PHONY: translation-check
translation-check: checked-imports $(OPT_HOST)
	$(MAKE) OPT=3 GROUP_LOCALS=0 $(TRANSLATION_INPUTS:%=file-%) $(TRANSLATION_INPUTS:%=emit-opt-%)
	$(MAKE) replay-modules REPLAY_MODULES="$(TRANSLATION_IMPORTS)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(TRANSLATION_IMPORTS)"
	mkdir -p build/translation
	$(call case-lines-of,$(sort $(foreach m,$(TRANSLATION_INPUTS),$(call case-generators,$(m)))),build/translation/cases)
	lake env tests/verified/checked-env.sh uv run tests/translation/check.py

# Check a supplied file against one export of a registered O3 module.
.PHONY: translation-file
translation-file: checked-imports
	$(MAKE) replay-modules REPLAY_MODULES="$(TRANSLATION_RULES) TestSupport.TranslationFile"
	$(MAKE) axioms-modules AUDIT_MODULES="$(TRANSLATION_RULES) TestSupport.TranslationFile"
	lake env tests/verified/checked-env.sh uv run tests/translation/file.py -- \
	  "$${MODULE:?expected MODULE}" "$${EXPORT:?expected EXPORT}" \
	  "$${RULE:?expected RULE}" "$${WASM:?expected WASM}"

# Reconstruct an ordered list of [export, rule] edits from the O3 and final files.
CHAIN_RULES := $(TRANSLATION_RULES) TestSupport.TranslationFile TestSupport.TranslationChain \
  TestSupport.Batch TestSupport.TranslationBatches TestSupport.TranslationTrials
.PHONY: translation-chain
translation-chain: checked-imports
	$(MAKE) replay-modules REPLAY_MODULES="$(CHAIN_RULES)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(CHAIN_RULES)"
	lake env tests/verified/checked-env.sh uv run tests/translation/file.py --chain -- \
	  "$${MODULE:?expected MODULE}" "$${STEPS:?expected STEPS}" "$${WASM:?expected WASM}"

# Counts cross LEB128 boundaries independently of the number of declaration groups.
.PHONY: grouped-locals
grouped-locals: checked-imports
	$(LEAN) --run tests/decoder/GroupedLocals.lean

# Round trips for both encodings on the same testsuite revision as make talos.
.PHONY: decoder-round-trips
decoder-round-trips: checked-imports
	mkdir -p build
	d=$$(mktemp -d build/decode-test.XXXXXXXX); trap 'rm -rf -- "$$d"' EXIT; \
	  talos=.lake/packages/WasmInterpreterLean; \
	  test -e $$talos/vendor/testsuite/.git || { echo "Run git -C $$talos submodule update --init vendor/testsuite" >&2; exit 1; }; \
	  rev=$$(git -C $$talos rev-parse HEAD:vendor/testsuite); \
	  git -C $$talos/vendor/testsuite archive "$$rev" -- ':(glob)*.wast' | tar -x -C "$$d"; \
	  for f in "$$d"/*.wast; do \
	    name=$${f##*/}; \
	    wasm-tools json-from-wast "$$f" --wasm-dir "$$d" -o "$$d/$${name%.wast}.json"; \
	  done; \
	  $(LEAN) --run tests/decoder/DecodeTest.lean wasm-tools "$$d"

# Compare the two completed opt-check runs at OPT, with GROUP_LOCALS=0 and 1.
.PHONY: grouped-report
grouped-report: opt-imports
	uv run tests/verified/optimized_report.py --compare-locals $(OPT_LEVEL)
	$(LEAN) --run tests/verified/OptimizedBodies.lean --group-locals $(OPT_LEVEL) >build/grouped/$(OPT_LEVEL)/bodies.csv.tmp
	mv build/grouped/$(OPT_LEVEL)/bodies.csv.tmp build/grouped/$(OPT_LEVEL)/bodies.csv

# Prepare checked files and expected results for the performance comparisons on a built tree.
PERF := build/performance
# Check the three runtime files too, then compare the three versions on one idle CPU.
.PHONY: translation-bench
translation-bench: translation-check $(PERF)/process $(PERF)/validate
	$(MAKE) OPT=runtime GROUP_LOCALS=0 $(TRANSLATION_INPUTS:%=emit-opt-%)
	lake env tests/verified/checked-env.sh uv run tests/translation/check.py --runtime
	mkdir -p $(PERF)/inputs
	uv run tests/native/bench_inputs.py $(PERF)/inputs
	$(LEAN) --run tests/translation/Inputs.lean >build/translation/inputs.txt.tmp
	mv build/translation/inputs.txt.tmp build/translation/inputs.txt
	uv run tests/performance/translation.py $(WASMTIME) --objcopy $(OBJCOPY)

# Check the seven single-export files and time the recurrence, scan, and planner.
TRIAL_MODULES := signed wgsl drone
TRIAL_IMPORTS := $(TRANSLATION_RULES) TestSupport.TranslationFile TestSupport.Batch TestSupport.TranslationTrials
TRIAL_DIR := build/translation/trials
.PHONY: translation-trials
translation-trials: checked-imports $(OPT_HOST) $(PERF)/process $(PERF)/validate
	$(MAKE) OPT=3 GROUP_LOCALS=0 $(TRIAL_MODULES:%=file-%) $(TRIAL_MODULES:%=emit-opt-%)
	$(MAKE) OPT=runtime GROUP_LOCALS=0 $(TRIAL_MODULES:%=file-opt-%)
	$(MAKE) OPT=runtime GROUP_LOCALS=0 $(TRIAL_MODULES:%=opt-replay-%)
	$(MAKE) replay-modules REPLAY_MODULES="$(TRIAL_IMPORTS)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(TRIAL_IMPORTS)"
	mkdir -p $(TRIAL_DIR) $(PERF)/inputs
	$(call case-lines-of,$(sort $(foreach m,$(TRIAL_MODULES),$(call case-generators,$(m)))),$(TRIAL_DIR)/cases)
	uv run tests/native/bench_inputs.py $(PERF)/inputs
	$(LEAN) --run tests/performance/Applications.lean >$(TRIAL_DIR)/applications.txt
	$(LEAN) --run tests/translation/TrialInputs.lean >$(TRIAL_DIR)/inputs.txt
	lake env tests/verified/checked-env.sh uv run tests/translation/trials.py $(WASMTIME) --objcopy $(OBJCOPY)

PERF_MODULES := lcg xorshift libsort gpt32
.PHONY: perf-inputs perf-cases
perf-inputs: $(PERF_MODULES:%=file-%) $(PERF_MODULES:%=opt-check-%) perf-cases
ifneq ($(OPT_FORMAT),)
	$(MAKE) GROUP_LOCALS=0 $(PERF_MODULES:%=opt-check-%)
endif
perf-cases: checked-imports
	mkdir -p $(PERF)/inputs
	uv run tests/native/bench_inputs.py $(PERF)/inputs
	$(LEAN) --run tests/performance/Cases.lean >$(PERF)/cases.txt.tmp
	mv $(PERF)/cases.txt.tmp $(PERF)/cases.txt

# After make build.  Check O3, its two replacements, and the separate in-place exports.
NUM_DIR := $(PERF)/numerical
NUM_TEST := tests/performance/numerical
NUM_MODULES := $(addprefix TestSupport.Numerical.,Program Fill Correct Compiled Entry Fuel Replacement Guard \
  Batches Inputs Reuse Resident Sessions ReuseFiles Depth Flat Counted Slices Visit Search Allocator Call Limits) \
  TestSupport.ArtifactAudit TestSupport.Batch
.PHONY: perf-numerical-files perf-numerical perf-numerical-bench
perf-numerical-files: checked-imports
	$(MAKE) OPT=3 GROUP_LOCALS=0 emit-opt-gpt32
	$(MAKE) replay-modules REPLAY_MODULES="$(NUM_MODULES)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(NUM_MODULES)"
	lake env tests/verified/checked-env.sh uv run $(NUM_TEST)/check.py replace
	lake env tests/verified/checked-env.sh uv run $(NUM_TEST)/check.py reuse

perf-numerical: perf-numerical-files perf-cases case-lines-gpt32 $(OPT_HOST) $(PERF)/calls
	$(LEAN) --run $(NUM_TEST)/Cases.lean >$(NUM_DIR)/edge.txt.tmp
	mv $(NUM_DIR)/edge.txt.tmp $(NUM_DIR)/edge.txt
	uv run $(NUM_TEST)/cases.py
	node tests/performance/counts.mjs --numerical >$(NUM_DIR)/counts.csv.tmp
	mv $(NUM_DIR)/counts.csv.tmp $(NUM_DIR)/counts.csv
	mkdir -p $(NUM_DIR)/models
	LEANEXE_GPT32_WASM=$(CURDIR)/$(NUM_DIR)/gpt32.wasm $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/tests/gpt32/wasm-host.mjs $(CURDIR)/$(NUM_DIR)/models

# After perf-inputs or opt-check.  Check the heap bounds and measure one call per input.
PERF_COUNTS := $(PERF)/counts-$(OPT_LEVEL)$(if $(OPT_FORMAT),-grouped).csv
.PHONY: perf-counts
perf-counts: opt-imports perf-cases
	tests/axioms.sh tests/performance/Bounds.lean
	node tests/performance/counts.mjs $(OPT_ARGS) >$(PERF_COUNTS).tmp
	mv $(PERF_COUNTS).tmp $(PERF_COUNTS)

# Optional native comparisons.  Keep the timer and the functions in separate translation units.
PERF_CC := -std=c11 -Wall -Wextra -Werror -O3 -ffp-contract=off -fno-math-errno
PERF_RS := --edition=2021 --crate-type=staticlib -C opt-level=3 -C panic=abort
.PHONY: perf-numerical-references
perf-numerical-references:
	mkdir -p $(NUM_DIR)
	$(CC) $(PERF_CC) -c $(NUM_TEST)/native.c -o $(NUM_DIR)/native.o
	$(CC) $(PERF_CC) $(NUM_DIR)/native.o $(NUM_TEST)/reference.c -lm -o $(NUM_DIR)/c
	rustc $(PERF_RS) $(NUM_TEST)/reference.rs -o $(NUM_DIR)/reference.a
	$(CC) $(PERF_CC) $(NUM_DIR)/native.o $(NUM_DIR)/reference.a -lm -ldl -lpthread -o $(NUM_DIR)/rust

perf-numerical-bench: perf-numerical perf-numerical-references $(PERF)/process
	uv run $(NUM_TEST)/bench.py $(WASMTIME) --cc "$(CC)" --cflags "$(PERF_CC)" --rflags "$(PERF_RS)"

.PHONY: perf-references
perf-references:
	mkdir -p $(PERF)
	$(CC) $(PERF_CC) -c tests/performance/driver.c -o $(PERF)/driver.o
	$(CC) $(PERF_CC) $(PERF)/driver.o tests/performance/reference.c -lm -o $(PERF)/c
	rustc $(PERF_RS) tests/performance/reference.rs -o $(PERF)/reference.a
	$(CC) $(PERF_CC) $(PERF)/driver.o $(PERF)/reference.a -lm -ldl -lpthread -o $(PERF)/rust

# After perf-inputs at the same OPT.  Run without other jobs on the selected CPU.
$(PERF)/process: tests/performance/process.c
	mkdir -p $(PERF)
	$(CC) -std=c11 -Wall -Wextra -Werror -O2 $< -o $@
.PHONY: perf-wasm perf-compare perf-compile perf-validate
perf-wasm: opt-imports $(OPT_HOST) $(PERF)/process
	uv run tests/performance/measure.py $(OPT_ARGS) $(WASMTIME)
perf-compare: opt-imports $(OPT_HOST) $(PERF)/process perf-references
	uv run tests/performance/measure.py $(OPT_ARGS) $(WASMTIME) --native \
	  --cc '$(CC)' --cflags '$(PERF_CC)' --rflags '$(PERF_RS)'

# After opt-check at all five levels.  Compare execution against OPT on the same CPU.
.PHONY: perf-levels
perf-levels: opt-imports perf-cases $(OPT_HOST) $(PERF)/process
	$(LEAN) --run tests/performance/Applications.lean >$(PERF)/levels.txt.tmp
	cat $(PERF)/cases.txt >>$(PERF)/levels.txt.tmp
	mv $(PERF)/levels.txt.tmp $(PERF)/levels.txt
	node tests/performance/counts.mjs --levels O0 O1 O2 O3 Os $(filter Oruntime,$(OPT_LEVEL)) >$(PERF)/levels.csv.tmp
	mv $(PERF)/levels.csv.tmp $(PERF)/levels.csv
	uv run tests/performance/measure.py $(OPT_ARGS) $(WASMTIME) --levels

# After opt-check at O2, O3, and runtime.  Time the remaining changed exports.
.PHONY: perf-extra
perf-extra: opt-imports perf-cases $(OPT_HOST) $(PERF)/process
	$(LEAN) --run tests/performance/Extra.lean >$(PERF)/extra.txt.tmp
	mv $(PERF)/extra.txt.tmp $(PERF)/extra.txt
	node tests/performance/counts.mjs --extra O2 O3 Oruntime >$(PERF)/extra.csv.tmp
	mv $(PERF)/extra.csv.tmp $(PERF)/extra.csv
	uv run tests/performance/measure.py $(OPT_FORMAT) Oruntime $(WASMTIME) --extra

# On a checked build, prove all calls on the exact FFT files before timing them.
FFT_PROOFS = TestSupport.Batch TestSupport.FftTiming TestSupport.FftPrecision TestSupport.FftRoundtrip
.PHONY: fft-o3 fft-files fft-bench
fft-o3: checked-imports
	$(MAKE) OPT=3 GROUP_LOCALS=0 emit-opt-fft

fft-files: fft-o3
	$(MAKE) OPT=runtime GROUP_LOCALS=0 emit-opt-fft
	$(MAKE) replay-modules REPLAY_MODULES="$(FFT_PROOFS)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(FFT_PROOFS)"
	lake env tests/verified/checked-env.sh uv run tests/fft/files.py
	$(LEAN) --run tests/fft/Inputs.lean >build/fft/inputs.txt.tmp
	mv build/fft/inputs.txt.tmp build/fft/inputs.txt

fft-bench: fft-files $(OPT_HOST) $(PERF)/process
	uv run tests/fft/time_fft.py $(WASMTIME) $(if $(FFT_CPU),--cpu $(FFT_CPU))

# Optional FFT files and timing runs on a checked tree.
FFT_VECTOR := $(addprefix TestSupport.FftVector.,Lanes Butterfly Program Layout Invariant Stages \
  Permutation Plan Scalar Conjugate Inverse Payload Setup Pair Prepare)
FFT_CALLS := TestSupport.FftArguments TestSupport.FftPartitions
FFT_SIMD_PROOFS := $(FFT_VECTOR) $(FFT_CALLS) TestSupport.ArtifactAudit

FFT_SINGLE_PROOFS := $(FFT_VECTOR) TestSupport.ArtifactAudit \
  $(addprefix TestSupport.FftVector.,Decimation Join SinglePlan Last SingleSpec SingleRun Single)

.PHONY: fft-single-files
fft-single-files: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tools/Emit.lean TestSupport.FftVector.SingleRun FftVector.Single.vector build/fft/single.wasm
	$(LEAN) --run tools/Emit.lean TestSupport.FftVector.SingleRun FftVector.Single.scalar build/fft/single-scalar.wasm
	wasm-tools validate build/fft/single.wasm
	wasm-tools validate build/fft/single-scalar.wasm
	$(MAKE) replay-modules REPLAY_MODULES="$(FFT_SINGLE_PROOFS)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(FFT_SINGLE_PROOFS)"
	lake env tests/verified/checked-env.sh uv run tests/fft/modules.py Single

.PHONY: fft-single-inputs
fft-single-inputs: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tests/fft/SimdInputs.lean --single >build/fft/single-inputs.txt.tmp
	mv build/fft/single-inputs.txt.tmp build/fft/single-inputs.txt

.PHONY: fft-single fft-single-bench
fft-single-bench: fft-references fft-files
fft-single fft-single-bench: fft-single-files fft-single-inputs build/fft/simd $(OPT_HOST) $(PERF)/process
	uv run tests/fft/single.py $(WASMTIME) --cc $(CC) $(if $(FFT_CPU),--cpu $(FFT_CPU)) $(if $(filter fft-single-bench,$@),--bench)

.PHONY: fft-large-inputs fft-large-bench
fft-large-inputs: fft-single-inputs
	$(LEAN) --run tests/fft/SimdInputs.lean --large >build/fft/large-inputs.txt.tmp
	mv build/fft/large-inputs.txt.tmp build/fft/large-inputs.txt

fft-large-bench: fft-references fft-files fft-single-files fft-large-inputs build/fft/simd $(OPT_HOST) $(PERF)/process
	uv run tests/fft/single.py $(WASMTIME) --cc $(CC) $(if $(FFT_CPU),--cpu $(FFT_CPU)) --bench --large

.PHONY: fft-simd-files
fft-simd-files: fft-o3
	mkdir -p build/fft
	$(LEAN) --run tools/Emit.lean TestSupport.FftVector.Inverse FftVector.paired build/fft/paired.wasm
	$(LEAN) --run tools/Emit.lean TestSupport.FftVector.Inverse FftVector.scalar build/fft/scalar.wasm
	wasm-tools validate build/fft/paired.wasm
	wasm-tools validate build/fft/scalar.wasm
	$(MAKE) replay-modules REPLAY_MODULES="$(FFT_SIMD_PROOFS)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(FFT_SIMD_PROOFS)"
	lake env tests/verified/checked-env.sh uv run tests/fft/modules.py Simd

.PHONY: fft-simd-inputs fft-simd fft-simd-bench
fft-simd-inputs: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tests/fft/SimdInputs.lean >build/fft/simd-inputs.txt.tmp
	mv build/fft/simd-inputs.txt.tmp build/fft/simd-inputs.txt

fft-simd fft-simd-bench: fft-simd-files fft-simd-inputs build/fft/simd $(OPT_HOST) $(PERF)/process
	uv run tests/fft/simd.py $(WASMTIME) $(if $(FFT_CPU),--cpu $(FFT_CPU)) $(if $(filter fft-simd-bench,$@),--bench)

# Prove the UTF-8, parsing, and memory-model statements without a device.
FFT_TRANSPOSE := $(addprefix TestSupport.FftDevice.,Kernels Execution WellFormed File) TestSupport.ArtifactAudit
.PHONY: fft-transpose-files
fft-transpose-files: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tools/EmitWgsl.lean TestSupport.FftDevice.Kernels \
	  Library.Numerics.Fourier.Fft.Device.webTranspose build/fft/move.wgsl
	$(LEAN) --run tools/EmitPtx.lean TestSupport.FftDevice.Kernels \
	  Library.Numerics.Fourier.Fft.Device.ptxTranspose build/fft/move.ptx
	$(MAKE) replay-modules REPLAY_MODULES="$(FFT_TRANSPOSE)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(FFT_TRANSPOSE)"
	lake env tests/verified/checked-env.sh uv run tests/fft/modules.py Transpose

# Check the binary64 butterfly, repeated launches and exact PTX without a GPU.
FFT_RADIX := $(addprefix LeanExe.PTX.,Syntax Semantics Print Parse RoundTrip Det Runs Launch Translate \
  Build Binary64 Writes) $(addprefix TestSupport.FftDevice.,Radix Arithmetic Store Index Addresses Load \
  Thread Launch Bound Sequence Gather GatherRead GatherLaunch GatherSequence File RadixFile) TestSupport.ArtifactAudit
.PHONY: fft-ptx-files
fft-ptx-files: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tools/EmitPtx.lean TestSupport.FftDevice.Radix \
	  Library.Numerics.Fourier.Fft.Radix.kernel build/fft/radix.ptx
	$(LEAN) --run tools/EmitPtx.lean TestSupport.FftDevice.Gather \
	  Library.Numerics.Fourier.Fft.Radix.Gather.kernel build/fft/gather.ptx
	$(MAKE) replay-modules REPLAY_MODULES="$(FFT_RADIX)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(FFT_RADIX)"
	lake env tests/verified/checked-env.sh uv run tests/fft/modules.py Radix

.PHONY: fft-ptx-inputs
fft-ptx-inputs: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tests/fft/RadixInputs.lean >build/fft/radix-inputs.txt.tmp
	mv build/fft/radix-inputs.txt.tmp build/fft/radix-inputs.txt

build/fft/radix: tests/fft/radix.c tests/performance/bench.h
	mkdir -p build/fft
	$(CC) $(PERF_CC) -I$${CUDA_HOME:-/usr/local/cuda}/include $< -lcuda -o $@

.PHONY: fft-ptx fft-ptx-bench
fft-ptx fft-ptx-bench: fft-ptx-files fft-ptx-inputs build/fft/radix build/tools/leanexe-cuda-host $(PERF)/process
	uv run tests/fft/radix.py --cc "$(CC)" --cflags "$(PERF_CC)" $(if $(FFT_CPU),--cpu $(FFT_CPU)) $(if $(filter fft-ptx-bench,$@),--bench)

# Test the checked files on WebGPU and CUDA.  The PTX test also needs ptxas in CUDA_HOME/bin.
FFT_DEVICE ?= both
.PHONY: fft-transpose fft-transpose-bench
fft-transpose fft-transpose-bench: fft-transpose-files \
    $(if $(filter both ptx,$(FFT_DEVICE)),build/tools/leanexe-cuda-host) \
    $(if $(filter both wgsl,$(FFT_DEVICE)),build/tools/leanexe-webgpu-host)
	uv run tests/fft/transpose.py --device $(FFT_DEVICE) $(if $(filter fft-transpose-bench,$@),--bench)

# Compare complete row partitions in one, two, and four Wasmtime instances.
.PHONY: fft-workers-inputs fft-workers
fft-workers-inputs: checked-imports
	mkdir -p build/fft
	$(LEAN) --run tests/fft/WorkerInputs.lean >build/fft/workers.txt.tmp
	mv build/fft/workers.txt.tmp build/fft/workers.txt

fft-workers: fft-simd-files fft-workers-inputs $(OPT_HOST) $(PERF)/process
	uv run tests/fft/workers.py $(WASMTIME) $(if $(FFT_CPUS),--cpus $(FFT_CPUS)) \
	  $(if $(FFT_DRIVER_CPU),--driver $(FFT_DRIVER_CPU))

# On a checked tree, prove the optional O3 FFT files and compare them with direct sums.
FFT_EXTENDED := $(FFT_PROOFS) \
  $(addprefix Library.Numerics.Fourier.Fft.,Extended.Algorithms MixedProgram Extended.Program) \
  $(addprefix TestSupport.FftExtended.,Direct Compiled Correct Packed Axes Dual \
  Budget Hold Session RealBudget AxesBound AxesBudget AxesProof AxesInverse RealAccuracy Accuracy PlanRound \
  GeneralCorrect GeneralInverse GeneralBounds GeneralBudget GeneralAccuracy) TestSupport.ArtifactAudit
FFT_GROUPS := fft-file-Plans fft-file-Real fft-file-Rectangle fft-file-General

.PHONY: fft-extended-proofs $(FFT_GROUPS) fft-extended-files fft-extended
fft-extended-proofs: checked-imports
	$(MAKE) replay-modules REPLAY_MODULES="$(FFT_EXTENDED)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(FFT_EXTENDED)"

$(FFT_GROUPS): fft-extended-proofs
	lake env tests/verified/checked-env.sh uv run tests/fft/modules.py $(patsubst fft-file-%,%,$@)

fft-extended-files: $(FFT_GROUPS)

fft-extended: fft-extended-files $(OPT_HOST)
	uv run tests/fft/extended.py

.PHONY: fft-extended-inputs fft-extended-bench
fft-extended-inputs: checked-imports
	mkdir -p build/fft/extended
	$(LEAN) --run tests/fft/ExtendedInputs.lean >build/fft/extended/shapes.txt.tmp
	mv build/fft/extended/shapes.txt.tmp build/fft/extended/shapes.txt

fft-extended-bench: fft-extended-files fft-extended-inputs fft-files $(OPT_HOST) $(PERF)/process
	uv run tests/fft/time_extended.py $(WASMTIME) $(if $(FFT_CPU),--cpu $(FFT_CPU))

# On a checked build, prove reuse of one word array and time complete Wasmtime sessions.
.PHONY: perf-session
perf-session: perf-cases $(OPT_HOST) $(PERF)/process
	$(MAKE) OPT=runtime GROUP_LOCALS=0 file-opt-libwordreductions
	$(MAKE) OPT=runtime GROUP_LOCALS=0 opt-replay-libwordreductions
	tests/axioms.sh tests/performance/Session.lean
	$(LEAN) --run tests/performance/Applications.lean >$(PERF)/session.txt.tmp
	mv $(PERF)/session.txt.tmp $(PERF)/session.txt
	uv run tests/performance/session.py $(WASMTIME)

# After opt-check for both variants.  Time validation in memory and compilation in fresh processes.
perf-validate: opt-imports $(OPT_HOST) $(PERF)/process $(PERF)/validate
	uv run tests/performance/compile.py $(OPT_ARGS) $(WASMTIME) --validate
perf-compile: opt-imports $(OPT_HOST) $(PERF)/process
	uv run tests/performance/compile.py $(OPT_ARGS) $(WASMTIME) --objcopy $(OBJCOPY)

# Compare five completed opt-check runs against the canonical files and cases.
.PHONY: opt-corpus
opt-corpus: checked-imports
	uv run tests/verified/optimized_report.py
	$(LEAN) --run tests/verified/OptimizedBodies.lean O0 O1 O2 O3 Os >build/optimized/bodies.csv.tmp
	mv build/optimized/bodies.csv.tmp build/optimized/bodies.csv

# After opt-check at O2, O3 and Oruntime.  Check the proof inventories, cases and in-memory results.
.PHONY: runtime-report
runtime-report: checked-imports
	uv run tests/verified/optimized_report.py O2 O3 Oruntime
	$(LEAN) --run tests/verified/OptimizedBodies.lean O2 O3 Oruntime >build/optimized/Oruntime/bodies.csv.tmp
	mv build/optimized/Oruntime/bodies.csv.tmp build/optimized/Oruntime/bodies.csv

# Check both generator specifications on the files for the runtime profile.
.PHONY: opt-master
opt-master: checked-imports
	$(MAKE) OPT=runtime GROUP_LOCALS=0 file-opt-lcg file-opt-xorshift
	tests/axioms.sh tests/memory/Master.lean

# A smaller gate for make check. Reuse the canonical outputs and the real
# Wasmtime host. Include a reflected program and a hand-written one.
OPT_SAMPLE := poly mix loops gcd modes modes_nested byhand drone randomChoice randomHistogram
.PHONY: opt-smoke opt-smoke-verify grouped-sample
opt-smoke-verify: $(OPT_HOST)
	modules=$$(awk -F: 'index(" $(OPT_SAMPLE) ", " " $$3 " ") {print $$1}' tests/verified/modules.txt | sort -u); \
	lake -R -K leanThreads=1 build Verified.Memory.Optimized $$modules
	$(MAKE) axioms-modules AUDIT_MODULES=Verified.Memory.Optimized
	mkdir -p $(OPT_DIR)
	$(MAKE) opt-smoke $(OPT_SAMPLE:%=file-opt-%) | tee $(OPT_DIR)/smoke.log
	for proof in poly.implements histogram.trapFree histogram_callSpec pick_callSpec gcd_call; do \
	  grep -F "'optimized.$$proof' " $(OPT_DIR)/smoke.log >/dev/null; done

grouped-sample: opt-imports emit-poly
	node tools/optimized.mjs --group-locals emit $(OPT_LEVEL) poly
	node tools/optimized.mjs --group-locals verify $(OPT_LEVEL) poly
	node tests/verified/optimized-negative.mjs build/grouped/$(OPT_LEVEL)

opt-smoke: $(OPT_SAMPLE:%=emit-opt-%) file-opt-poly file-opt-byhand $(OPT_HOST) $(if $(OPT_FORMAT),,grouped-sample)
	node tests/verified/optimized.mjs $(OPT_DIR)
	node tests/verified/optimized-negative.mjs $(OPT_DIR)

# The numerical functions' accuracy, and the limb arithmetic of the string conversions, in native
# Lean against references computed with Lean's integers.
ACCURACY := $(basename $(notdir $(wildcard tests/TestSupport/Numerics/*Accuracy.lean)))
accuracy: $(ACCURACY:%=accuracy-%) uscale
accuracy-BesselAccuracy: bessel-boundary
bessel-boundary: checked-imports
	tests/axioms.sh tests/verified/BesselBoundary.lean
	tests/axioms.sh tests/verified/BesselReal.lean
$(ACCURACY:%=accuracy-%): accuracy-%:
	$(LEAN) --run tests/TestSupport/Numerics/$*.lean
uscale:
	$(LEAN) --run Library/Numerics/Arithmetic/Uscale/UscaleCheck.lean

# Validate the word adapter independently before applying it to the V8 probe.
float-words: checked-imports build/tools/leanexe-wasmtime-host
	mkdir -p build/verified
	tests/axioms.sh LeanExe/ProofKit/NaNWords.lean
	wasm-tools parse hosts/float-words.wat -o build/verified/float-words.wasm
	wasm-tools validate build/verified/float-words.wasm
	node tests/verified/float-words.mjs

# REQUIRE_V8=1 enforces canonical NaNs on raw V8 results too. See docs/design.md.
float-bits: float-words emit-floats emit-floats32 build/tools/leanexe-wasmtime-host
	node tests/verified/float-bits.mjs $(WASMTIME) $(if $(filter 1,$(REQUIRE_V8)),--require-v8)

# The compiled modules of the rounding, remainder, hypot, cbrt, sincos, and logsumexp families in
# the Wasmtime host against references computed exactly in Python, with integers, fractions, and
# mpmath.  Needs uv and the Wasmtime host.
float64-check: emit-rounding emit-remainder emit-hypot emit-cbrt emit-sincos emit-logsumexp
	uv run tests/float64/check.py --jobs $(WORKERS)

# Compiler checks outside the libraries: the typed trees' theorems and their well-formedness, tree
# fields under if, the order of array and buffer trees, and the checks before reflection.
verified-checks:
	$(LEAN) tests/verified/TypedTreesAxioms.lean
	$(LEAN) tests/verified/TreeFieldConditions.lean
	$(LEAN) tests/verified/ArrayTreesOrder.lean
	$(LEAN) tests/verified/BufferTreesOrder.lean
	$(LEAN) tests/verified/ReflectionChecks.lean

# The drone module against the reference implementation's results.  Needs the Wasmtime host.
drone: emit-drone
	cut -d'|' -f2- tests/drone/cases.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/drone.wasm
	sed 's/^\([^|]*\)/compute|array-u64|array-u64:\1/' tests/drone/corpus.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/drone.wasm

# The GPT module on the cases of tests/gpt/Cases.lean, and its sessions.  Needs the Wasmtime host.
gpt: emit-gpt
	$(LEAN) --run tests/gpt/Cases.lean 2>build/gpt.err | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/gpt.wasm
	! grep -v -x $(PANICS) build/gpt.err
	tests/gpt/sessions.sh

# The Euler module and the sums module on the module cases.  Needs the Wasmtime host.
module-cases: emit-euler emit-sums module-case-lines
	sed -n 's/^euler|//p' build/module-cases.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/euler.wasm
	sed -n 's/^shapes|//p' build/module-cases.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/sums.wasm

# Calls of the insert module in one session, in chunks, and one by one must agree.  Needs uv and
# the Wasmtime host.
chunks: emit-insert
	uv run tests/modules/chunks.py

# The error-free transformations and compensated sums of the module errorfree against exact rational
# arithmetic: the exactness of TwoSum, Fast2Sum, the splitting, and both TwoProducts under their
# hypotheses, and the bounds of Kahan's summation, Sum2, and Dot2 on random and ill-conditioned
# inputs.  Needs uv and the Wasmtime host.
errorfree: emit-errorfree
	uv run tests/errorfree/check.py --jobs $(WORKERS)

# The binary64 key module against a model of IEEE 754-2019's totalOrder written from the clause.
# Needs uv and the Wasmtime host.
floatkeys: emit-floatKeys
	uv run tests/floatkeys/check.py

# The line rating module against its Python mirror, the mirror against the console's tables, the
# demo's figure, and the console's tests.  Needs uv, Node, and the Wasmtime host.
linerating: emit-linerating
	uv run tests/linerating/linerating.py cases --random 500
	uv run tests/linerating/ieee738.py test
	uv run tests/linerating/figure.py build/linerating.svg
	cmp build/linerating.svg Demos/LineRating/rating.svg
	node --test --test-concurrency=$(WORKERS) tests/linerating/console/*.test.mjs

# The line rating forecast's gate in Wasmtime with the line rating module's rate: the composed
# decisions of the representative cases, the gate's bounds against a reference solution of the
# forecast model, and the gate's status conditions.  Needs uv and the Wasmtime host.
lineratingforecast: emit-lineratingforecast emit-linerating
	uv run tests/lineratingforecast/check.py build/tools/leanexe-wasmtime-host \
	  build/verified/lineratingforecast.wasm build/verified/linerating.wasm

# SGP4 and its enclosing form in native Lean against the reference states of
# tests/sgp4/near-earth.out.  Needs uv.
sgp4:
	uv run tests/sgp4/reference.py $(BIN)/verified-cases-sgp4 $(BIN)/verified-cases-sgp4box

# The regular expression specification against Python's re.fullmatch.  Needs uv.
regex:
	$(BIN)/regex-python-cases | uv run tests/regex/python_check.py

# Test-only comparison. Requires the burgers-compare Lean executable.
burgers-compare: burgers-benchmark
	uv run tests/burgers/compare.py

# Check the budget in Wasmtime and count coefficient loads with Node and wasm-tools.
burgers-benchmark: emit-burgers
	uv run tests/burgers/benchmark.py

# The Burgers checker of the module burgers in Wasmtime against rigorous rational arithmetic: the
# input check, and the residual, slope, initial, and solution-error bounds against rational
# enclosures at sample points with pi from Machin's formula and cos and sin from Taylor series.
# Needs uv and the Wasmtime host.
burgers: emit-burgers
	uv run tests/burgers/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/burgers.wasm

# The Kuramoto-Sivashinsky checker of the module ks in Wasmtime against rigorous rational
# arithmetic: the input check, and the residual, slope, initial, and solution-error bounds against
# rational enclosures at sample points, with the known solutions and the growth of the bound in
# time.  Needs uv and the Wasmtime host.
ks: emit-ks
	uv run tests/ks/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/ks.wasm

# The heat checker of the module heat in Wasmtime against exact rational arithmetic: the input
# check, the residual, bottom, side, and solution-error bounds against the exact interval
# evaluation and against sampled values, the statuses, and known solutions.  Needs uv and the
# Wasmtime host.
heat: emit-heat
	uv run tests/heat/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/heat.wasm

# The polynomial module's Horner, derivative, Clenshaw, and interval results in Wasmtime against
# exact rational values, the proved bounds, and the range of each polynomial on each interval.
# Needs uv and the Wasmtime host.
polynomial: emit-polynomial
	uv run tests/polynomial/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/polynomial.wasm

# The radix-2 transform of the module fft in Wasmtime against enclosures of the exact transform that
# Python's integers and fractions compute, with the bound of fft_master, the direct transform dft of
# the module fourier on the same signals, the lengths that it rejects, and the time per call of both.
# Needs uv and the Wasmtime host.
fft: emit-fft emit-fourier
	uv run tests/fft/check.py build/tools/leanexe-wasmtime-host build/verified/fft.wasm \
	  build/verified/fourier.wasm

# The spectral sum of the module spectral in Wasmtime against exact enclosures of the sum and its
# first two derivatives that Python's integers and fractions compute, at sample points of each cell
# and sample coefficients in each box, with the statuses of invalid and overflowing input, the
# widths as the cell shrinks and as the modes grow, and the time per call; then with three seeded
# faults, each of which the check must detect.  Needs uv and the Wasmtime host.
spectral: emit-spectral
	uv run tests/spectral/check.py build/tools/leanexe-wasmtime-host build/verified/spectral.wasm
	for f in narrow status sign; do \
	  uv run tests/spectral/check.py build/tools/leanexe-wasmtime-host build/verified/spectral.wasm \
	    --fault $$f; \
	done

# The continuum Fourier layer of the module fourierlayer in Wasmtime against exact enclosures of
# the layer and its first two derivatives that Python's integers and fractions compute at sample
# points of every cell, for members of the input families of trigJets, with the statuses of
# invalid and overflowing input, the paper's grid-blind perturbation, the widths against an
# interval reference evaluator as the mesh is refined, and the time per call; then with three
# seeded faults, each of which the check must detect.  Needs uv and the Wasmtime host.
fourierlayer: emit-fourierlayer
	uv run tests/fourierlayer/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/fourierlayer.wasm
	for f in narrow status sign; do \
	  uv run tests/fourierlayer/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	    build/verified/fourierlayer.wasm --fault $$f; \
	done

# The small continuum Fourier neural operator of the module fno in Wasmtime against an independent
# exact-rational reference of the continuum model at sample points of every cell, with the
# statuses of invalid, unsupported, and overflowing networks, the discrete network on a grid, the
# widths as the mesh is refined, and the time per call; then with three seeded faults, each of
# which the check must detect.  Needs uv and the Wasmtime host.
fno: emit-fno
	uv run tests/fno/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/fno.wasm
	for f in narrow status shift; do \
	  uv run tests/fno/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	    build/verified/fno.wasm --fault $$f; \
	done

# The cell module's statuses, cell intervals, region bounds, and spreads in Wasmtime against its
# specification, exact rational values, the exact ranges of polynomials, and
# rigorous enclosures of sinusoids, with a perturbation of a sinusoid that vanishes at the nodes,
# and then with five seeded faults, each of which the check must detect.  Needs uv and the Wasmtime
# host.
cells: emit-libcells
	uv run tests/cells/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libcells.wasm
	for f in wide drop status slope spread; do \
	  uv run tests/cells/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libcells.wasm --fault $$f; \
	done

# The Poisson checker's reports in Wasmtime against its specification, with the
# exact solutions, residuals, and errors of polynomial problems in rational arithmetic: the examples
# that its README cites, a residual that the nodes miss, candidates of a collocation solver, random
# problems, inputs near the thresholds of its acceptance theorem, and invalid input; then with seven
# seeded faults, each of which the check must detect.  Needs uv and the Wasmtime host.
poisson: emit-libpoisson
	uv run tests/poisson/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoisson.wasm
	for f in bound residual status valid accept residual-ceiling boundary-ceiling; do \
	  uv run tests/poisson/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoisson.wasm --fault $$f; \
	done

# The two-dimensional Poisson checker's reports in Wasmtime against its
# specification, in rational arithmetic: a unit-square example with perturbed candidates on meshes
# of 1 to 128 cells per side, constant shifts, an error at a corner, harmonic boundary data, random
# problems with polynomial solutions, inputs near the thresholds of its acceptance theorem, and
# invalid input; then with eight seeded faults, each of which the check must detect.  Needs uv and
# the Wasmtime host.
poisson2: emit-libpoisson2
	uv run tests/poisson2/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoisson2.wasm
	for f in bound residual boundary status valid accept residual-ceiling boundary-ceiling; do \
	  uv run tests/poisson2/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoisson2.wasm --fault $$f; \
	done

# The network checker's reports in Wasmtime against its specification, in rational
# arithmetic with tanh enclosed rigorously: a network fitted to the solution x (1 - x) on meshes of
# 1 to 1024 cells, a cancelling pair of neurons, a steep neuron, random networks and problems,
# overflowing, subnormal, and signed-zero parameters, inputs near the thresholds of its acceptance
# theorem, and invalid input; then with eight seeded faults, each of which the check must detect.
# Needs uv and the Wasmtime host.
poissonnet: emit-libpoissonnet
	uv run tests/poissonnet/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoissonnet.wasm
	for f in bound residual boundary status valid accept residual-ceiling boundary-ceiling; do \
	  uv run tests/poissonnet/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoissonnet.wasm --fault $$f; \
	done

# The Fourier network's Poisson checker in Wasmtime against its specification and the exact
# rational reference of the network family's check, with exact solutions of trigonometric
# forcings, invalid and rejected input, and the published 1D Poisson checkpoint of
# tests/poissonfno/companion.json, which must get status 2 at the tolerance 0.02 on 64, 225, 256,
# and 1024 cells, with float64 diagnostics and the checkpoint's predictions at every grid point;
# then with five seeded faults, each of which the check must detect.  Needs uv and the Wasmtime
# host.
poissonfno: emit-libpoissonfno emit-fno
	uv run tests/poissonfno/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/libpoissonfno.wasm build/verified/fno.wasm
	for f in bound residual boundary status valid; do \
	  uv run tests/poissonfno/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	    build/verified/libpoissonfno.wasm build/verified/fno.wasm --fault $$f; \
	done

# The comparison checker's reports in Wasmtime against its specification: the outward-rounded
# tests and words transcribed in binary64, and the other clauses in rational arithmetic, with the
# exact solutions of polynomial forcings, on the example family on meshes of 1 to 1024 cells, random
# quadratic forcings and polynomial candidates with proposals from the discrete systems, wrong
# interior and boundary proposals, both sides of the exact threshold 1/50, scaled, overflowing,
# subnormal, and signed-zero words, and invalid arrays of each kind; then with eight seeded faults,
# each of which the check must detect.  Needs uv and the Wasmtime host.
poissoncmp: emit-libpoissoncmp
	uv run tests/poissoncmp/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoissoncmp.wasm
	for f in bound nodal residual status valid accept unconfirmed node; do \
	  uv run tests/poissoncmp/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libpoissoncmp.wasm --fault $$f; \
	done

# The learned operator's checker in Wasmtime on the stored operator with the supplied proposals:
# the reports against the replies stored with the proposals and against the separate exports
# composed in Node, the clauses of status 0 or 2 in exact rational arithmetic with the nodal bracket
# of the exact solution, malformed input, unconfirmed proposals, and failed calculations; then with
# five seeded faults, each of which the check must detect.  Needs uv, Node, and the Wasmtime host.
poissonlearned: emit-libpoissonlearned emit-fourierlift emit-spectral emit-libjets emit-libpoissoncmp
	uv run tests/poissonlearned/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/libpoissonlearned.wasm build/verified
	for f in status bound node words accept; do \
	  uv run tests/poissonlearned/check.py --jobs $(WORKERS) --fault $$f build/tools/leanexe-wasmtime-host \
	    build/verified/libpoissonlearned.wasm build/verified || exit 1; \
	done

# The Helmholtz checker's reports in Wasmtime against its specification, in rational
# arithmetic with the exact periodic solution, whose sines and cosines the check bounds rigorously:
# the example u = x^2 (1 - x)^2 with perturbed candidates, a sweep of the wave number toward the
# resonances 2 pi and 8 pi, a trigonometric forcing at a wave number near 8 pi, candidates with
# jumps, random problems, the resonances themselves, and invalid input; then with seven seeded
# faults, each of which the check must detect.  Needs uv and the Wasmtime host.
helmholtz: emit-libhelmholtz
	uv run tests/helmholtz/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libhelmholtz.wasm
	for f in bound residual jump0 jump1 gain status valid; do \
	  uv run tests/helmholtz/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libhelmholtz.wasm --fault $$f; \
	done

# The jet module's sums, products, affine maps, tanh, and sharp tanh in Wasmtime against the clauses
# of its specification in exact rational arithmetic, the values and derivatives of polynomials and of
# tanh of polynomials on cells, and networks of affine layers with pointwise squares and with one or
# two tanh layers, then with six seeded faults, each of which the check must detect.  Needs uv and
# the Wasmtime host.
jets: emit-libjets
	uv run tests/jets/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libjets.wasm
	for f in widen accept sign vec sharp loose; do \
	  uv run tests/jets/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libjets.wasm --fault $$f; \
	done

# The affine forms of the module libforms in Wasmtime against the clauses of their specification
# in exact rational arithmetic, x - x and linear networks against the interval affine map of
# liblinalgaffine and the exact range, forms through tanh against the interval tanh of libjets, then
# with three seeded faults, each of which the check must detect.  Needs uv and the Wasmtime host.
forms: emit-libforms emit-liblinalgaffine emit-libjets
	uv run tests/forms/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libforms.wasm build/verified/liblinalgaffine.wasm build/verified/libjets.wasm
	for f in residual range tanh; do \
	  uv run tests/forms/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libforms.wasm build/verified/liblinalgaffine.wasm build/verified/libjets.wasm --fault $$f; \
	done

# The tanh relaxations of the module librelax in Wasmtime against the clauses of their
# specification with exact rational enclosures of tanh, false proposals that must not be certified,
# and the slack that chord and tangent relaxations need on partitions, then with two seeded faults,
# each of which the check must detect.  Needs uv and the Wasmtime host.
relax: emit-librelax
	uv run tests/relax/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/librelax.wasm
	for f in accept slope; do \
	  uv run tests/relax/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/librelax.wasm --fault $$f; \
	done

# The panel integrator of the module libintegration in Wasmtime against exact rational arithmetic:
# the statuses, the inclusion of the exact range and the integral in each accepted result, the
# distance and acceptance clauses of integratePanels_master and integratePolynomial_master, the
# enclosures' widths under refinement, and the midpoint rule.  Needs uv and the Wasmtime host.
integration: emit-libintegration
	uv run tests/integration/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/libintegration.wasm

# The Fourier coefficients of the module libfouriercoeff in Wasmtime against exact rational
# arithmetic: the statuses, the inclusion of the exact coefficients of constants, sinusoids, a
# parabola, and a perturbation that vanishes at the nodes, the zero-mode and symmetry checks, an
# independent interval quadrature, and the widths and times as the mesh and the modes grow.  Needs uv
# and the Wasmtime host.
fouriercoeff: emit-libfouriercoeff
	uv run tests/fouriercoeff/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/libfouriercoeff.wasm

# The bridge from the transform's output to the Fourier coefficients, module fftbridge, in Wasmtime
# against exact rational arithmetic: the statuses, the radius, the inclusion of the exact
# coefficients of trigonometric polynomials and of smooth periodic functions whose samples have
# rigorous error bounds, the acceptance clause, and the comparison of the intervals' widths and
# times with the direct enclosures of libfouriercoeff; then with seeded faults, each of which the
# check must detect.  Needs uv and the Wasmtime host.
fftbridge: emit-fftbridge emit-libfouriercoeff
	uv run tests/fftbridge/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/fftbridge.wasm \
	  build/verified/libfouriercoeff.wasm
	for f in radius alias slot status accept fft wide; do \
	  uv run tests/fftbridge/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/fftbridge.wasm \
	    build/verified/libfouriercoeff.wasm --fault $$f; \
	done

# The lifted forcing, module fourierlift, in Wasmtime on a stored parameter vector of a trained
# Fourier neural operator, the JSON file that COMPANION names: the coefficients for N = 32, 512, 1024,
# and 2048 against trapezoid sums on 2^15 nodes, the half-widths against the lifting estimate in
# exact rationals, the jets on cells, invalid input, and failed calculations.  Each seeded
# fault must be detected.  Needs uv and the Wasmtime host.
COMPANION ?= tests/poissonfno/companion.json
fourierlift: emit-fourierlift
	@test -n "$(COMPANION)" || { echo 'fourierlift: set COMPANION to the parameter file' >&2; exit 1; }
	uv run tests/fourierlift/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/fourierlift.wasm "$(COMPANION)"
	for f in shrink swap shift conj alias; do \
	  uv run tests/fourierlift/check.py --jobs $(WORKERS) --fault $$f build/tools/leanexe-wasmtime-host \
	    build/verified/fourierlift.wasm "$(COMPANION)" || exit 1; \
	done

# The linear functional of a Fourier layer, module fourierfunctional, in Wasmtime against exact
# rational arithmetic: the substitution identity over Q[1/(2 pi)], the words of an independent
# model of the program, the statuses, the ideal interval and the slack, the first slack expression's
# failure, the inclusion of exact values, and the widths against the direct evaluation and the exact
# range; then with seeded faults in the composed coefficients, each of which the check must detect.
# Needs uv and the Wasmtime host.
fourierfunctional: emit-fourierfunctional
	uv run tests/fourierfunctional/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/fourierfunctional.wasm
	for f in half sign-pc sign-cross swap drop-bq0; do \
	  uv run tests/fourierfunctional/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	    build/verified/fourierfunctional.wasm --fault $$f; \
	done

# The two-point Gauss-Legendre rule of the module libgausslegendre in Wasmtime against exact
# rational arithmetic: the isolation of the nodes, the statuses, the inclusion of exact integrals,
# acceptance, and the total sound widths against the panel and midpoint rules of libintegration at
# equal numbers of evaluations.  Needs uv and the Wasmtime host.
gausslegendre: emit-libgausslegendre emit-libintegration
	uv run tests/gausslegendre/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/libgausslegendre.wasm build/verified/libintegration.wasm

# Simpson's rule of the module libsimpson in Wasmtime against exact rational arithmetic: the
# statuses, the bracket of the composite rule widened by its remainder bound, and the inclusion of
# the integrals of x^4, of e^x with rigorous certificates, and of polynomials in each accepted
# result; the widths against the number of cells next to the panel rules of libintegration; and the
# time of a call.  Needs uv and the Wasmtime host.
simpson: emit-libsimpson emit-libintegration
	uv run tests/simpson/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libsimpson.wasm \
	  build/verified/libintegration.wasm

# The adaptive cover of the module libadaptive in Wasmtime against exact rational arithmetic: the
# statuses, the inclusion of the exact integral of the polynomial in each result with status 0 or
# 2, the width of each result with status 0 against the tolerance, and the cells and widths that
# the march reaches for tolerances and budgets.  Needs uv and the Wasmtime host.
integration-adaptive: emit-libadaptive
	uv run tests/adaptive/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libadaptive.wasm

# The certified weighted sums of the module liblinalgcontraction in Wasmtime against exact rational
# arithmetic: the statuses, the inclusion of the widened exact ranges in each accepted result, the
# distance and acceptance clauses of weightedSum_master and complexWeightedSum_master, binary64's
# ordinary sums, and Gauss-Legendre sums with their remainders.  Needs uv and the Wasmtime host.
linalgcontraction: emit-liblinalgcontraction
	uv run tests/linalgcontraction/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalgcontraction.wasm

# The CROWN bound of the module libcrown in Wasmtime against the clauses of its specification, with
# the network evaluated in rational interval arithmetic with enclosures of tanh at sampled inputs,
# the precision on networks of one map, the distance from the exact backward substitution with the
# boxes of jetAffine and jetLayer of libjets and the lines of tanhRelax of librelax, x - x, a false
# proposal that must give status 2, and the widths against interval propagation through jetLayer,
# then with four seeded faults, each of which the check must detect.
# Needs uv and the Wasmtime host.
crown: emit-libcrown emit-libjets emit-librelax
	uv run tests/crown/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libcrown.wasm build/verified/libjets.wasm build/verified/librelax.wasm
	for f in narrow widen accept reject; do \
	  uv run tests/crown/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host build/verified/libcrown.wasm build/verified/libjets.wasm build/verified/librelax.wasm --fault $$f; \
	done

# The channel contractions of the module liblinalgchannel in Wasmtime against exact rational
# arithmetic: the statuses, the inclusion of the exact coordinate ranges of every box in each
# accepted result, and the distance and acceptance clauses of channelAffine_master and
# channelMatVec_master.  Needs uv and the Wasmtime host.
linalgchannel: emit-liblinalgchannel
	uv run tests/linalgchannel/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalgchannel.wasm

# The binary32 channel contraction's PTX kernel on the NVIDIA GPU through leanexe-cuda-host: the
# case lines of native Lean bit for bit from the cubin, which ptxas compiles with -O3 --fmad=false
# for the GPU's compute capability, and from the PTX text; a corpus on the GPU and in the
# WebAssembly module of liblinalgchannel32, word for word, against exact rational arithmetic and
# every clause of Meets; the widths of liblinalgchannel's binary64 channelAffine on the same values;
# and the kernel's time apart from the transfers.  Needs uv, the Wasmtime and CUDA hosts, and ptxas
# of the CUDA toolkit in CUDA_HOME, /usr/local/cuda unless set.
linalgchannel32: emit-liblinalgchannel32 emit-liblinalgchannel build/tools/leanexe-cuda-host
	mkdir -p build/ptx
	$(LEAN) --run tools/EmitPtx.lean Library.Numerics.LinearAlgebra.Interval.Channel32.Ptx \
	  Library.Numerics.LinearAlgebra.Interval.Channel32.ptxChanAffine32Kernel build/ptx/linalgChannel32.ptx
	arch=$$(build/tools/leanexe-cuda-host info | sed -n 's/^compute capability \([0-9]*\)\.\([0-9]*\)$$/sm_\1\2/p'); \
	  $${CUDA_HOME:-/usr/local/cuda}/bin/ptxas -arch=$$arch -O3 --fmad=false build/ptx/linalgChannel32.ptx \
	  -o build/ptx/linalgChannel32.cubin
	$(LEAN) --run tests/linalgchannel32/PtxCases.lean >build/ptx/linalgChannel32-cases.txt \
	  2>build/ptx/linalgChannel32-cases.err
	! grep -v -x $(PANICS) build/ptx/linalgChannel32-cases.err
	uv run tests/linalgchannel32/check.py build/tools/leanexe-cuda-host build/ptx/linalgChannel32.cubin \
	  build/ptx/linalgChannel32.ptx build/tools/leanexe-wasmtime-host build/verified/liblinalgchannel32.wasm \
	  build/verified/liblinalgchannel.wasm build/ptx/linalgChannel32-cases.txt

# The host program of the binary32 channel contraction on contiguous binary32 tensors: the session
# lines of Library.Numerics.LinearAlgebra.Interval.Channel32Host.hostCmds from native Lean, for a
# corpus of tensor files that tests/linalgchannel32host/check.py writes; the buffers against the
# tensors that Python decodes and against check32 and unpack32 of liblinalgchannel32host in
# Wasmtime; and the lines run on the NVIDIA GPU through leanexe-cuda-host, with the kernel that
# ptxas compiles with -O3 --fmad=false, against native Lean and chanAffine32 of
# liblinalgchannel32.  Needs uv, the Wasmtime and CUDA hosts, and ptxas of the CUDA toolkit in
# CUDA_HOME, /usr/local/cuda unless set.
linalgchannel32host: emit-liblinalgchannel32host emit-liblinalgchannel32 build/tools/leanexe-cuda-host
	mkdir -p build/ptx build/channel32host
	$(LEAN) --run tools/EmitPtx.lean Library.Numerics.LinearAlgebra.Interval.Channel32.Ptx \
	  Library.Numerics.LinearAlgebra.Interval.Channel32.ptxChanAffine32Kernel build/ptx/linalgChannel32Host.ptx
	arch=$$(build/tools/leanexe-cuda-host info | sed -n 's/^compute capability \([0-9]*\)\.\([0-9]*\)$$/sm_\1\2/p'); \
	  $${CUDA_HOME:-/usr/local/cuda}/bin/ptxas -arch=$$arch -O3 --fmad=false build/ptx/linalgChannel32Host.ptx \
	  -o build/ptx/linalgChannel32Host.cubin
	uv run tests/linalgchannel32host/check.py corpus build/channel32host
	$(LEAN) --run tests/linalgchannel32host/Lines.lean build/channel32host/manifest.txt \
	  >build/channel32host/lines.txt 2>build/channel32host/lines.err
	! grep -v -x $(PANICS) build/channel32host/lines.err
	uv run tests/linalgchannel32host/check.py check build/channel32host build/tools/leanexe-cuda-host \
	  build/ptx/linalgChannel32Host.cubin build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalgchannel32host.wasm build/verified/liblinalgchannel32.wasm

# The interval affine maps of the module liblinalgaffine in Wasmtime against exact rational
# arithmetic: the statuses, the inclusion of the exact coordinate ranges in each accepted result,
# the distance and acceptance clauses of intervalAffine_master and intervalMatVec_master, and
# binary64's sign-split rows rounded to nearest.  Needs uv and the Wasmtime host.
linalgaffine: emit-liblinalgaffine
	uv run tests/linalgaffine/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalgaffine.wasm

# The interval dot product of the module liblinalginterval in Wasmtime against exact rational
# arithmetic: the status of each case, the inclusion of the exact range in each accepted result,
# acceptance and the distance bound of intervalDot_master, the widths, and binary64's sign-split
# sums rounded to nearest.  Needs uv and the Wasmtime host.
linalginterval: emit-liblinalginterval
	uv run tests/linalginterval/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalginterval.wasm

# The trajectory module's certify in Wasmtime against enclosures in exact rationals of the analytic
# solutions of its test equations, with its status conditions and its bounds as the horizon grows.
# Needs uv and the Wasmtime host.
trajectory: emit-trajectory
	uv run tests/trajectory/check.py build/tools/leanexe-wasmtime-host build/verified/trajectory.wasm

# The positivity module's check in Wasmtime against the exact rational values of its fields: each
# witness of a refutation lies below the threshold, each certified bound lies at or below the
# field's least value, a field positive at the nodes of a grid is refuted between them, and the
# status conditions hold.  Needs uv and the Wasmtime host.
positivity: emit-positivity
	uv run tests/positivity/check.py build/tools/leanexe-wasmtime-host build/verified/positivity.wasm

# The error-inflated interval dot product of the module liblinalginflated in Wasmtime against
# exact rational arithmetic and against intervalDot of liblinalginterval: the status of each case,
# the inclusion of the exact range in each accepted result, the distance bound, acceptance, and
# rejection of dotEnclosure_master, and the widths, error bounds, magnitude envelopes, and times of
# the two programs.  Needs uv and the Wasmtime host.
linalginflated: emit-liblinalginflated emit-liblinalginterval
	uv run tests/linalginflated/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalginflated.wasm build/verified/liblinalginterval.wasm

# The interval affine map by error inflation of the module liblinalginflatedaffine in Wasmtime
# against exact rational arithmetic and against intervalAffine of liblinalgaffine: the status of
# each case, the inclusion of the exact ranges in each accepted result, the distance bound,
# acceptance, and rejection of intervalAffineInflated_master, and the widths, error bounds,
# statuses, and times of the two maps.  Needs uv and the Wasmtime host.
linalginflatedaffine: emit-liblinalginflatedaffine emit-liblinalgaffine
	uv run tests/linalginflatedaffine/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalginflatedaffine.wasm build/verified/liblinalgaffine.wasm

# The interval matrix product by error inflation of the module liblinalginflatedmatmul in
# Wasmtime against exact rational arithmetic, against intervalAffineBatch of liblinalgaffine and
# intervalAffineInflated of liblinalginflatedaffine, and against matMul of liblinalg64: every
# clause of intervalMatMul_master on each entry, and the widths, statuses, times, and allocations
# of the products on a sweep of sizes and on sparse, cancelling, and wide-range matrices.  Needs uv
# and the Wasmtime host.
linalginflatedmatmul: emit-liblinalginflatedmatmul emit-liblinalgaffine emit-liblinalginflatedaffine \
  emit-liblinalg64
	uv run tests/linalginflatedmatmul/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalginflatedmatmul.wasm build/verified/liblinalgaffine.wasm \
	  build/verified/liblinalginflatedaffine.wasm build/verified/liblinalg64.wasm

# The midpoint-radius product of interval matrices of the module liblinalginflatedmidrad in
# Wasmtime against exact rational arithmetic, against intervalMatMul of liblinalginflatedmatmul,
# intervalAffineBatch of liblinalgaffine, intervalAffineInflated of liblinalginflatedaffine, and
# matMul of liblinalg64, and against established interval matrix products computed exactly: every
# clause of midRadMul_master on each entry, and the widths, statuses, times, and allocations of the
# products.  Needs uv and the Wasmtime host.
linalginflatedmidrad: emit-liblinalginflatedmidrad emit-liblinalginflatedmatmul emit-liblinalgaffine \
  emit-liblinalginflatedaffine emit-liblinalg64
	uv run tests/linalginflatedmidrad/check.py --jobs $(WORKERS) build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalginflatedmidrad.wasm build/verified/liblinalginflatedmatmul.wasm \
	  build/verified/liblinalgaffine.wasm build/verified/liblinalginflatedaffine.wasm \
	  build/verified/liblinalg64.wasm

# Whether the sequential accumulation limits the speed of intervalMatMul and midRadMul: the passes of
# their entries over all entries of a product, in the programs' left-to-right order, unrolled four
# times in that order, and with four independent accumulators, timed in Wasmtime against the full
# products.  tests/linalginflatedmatmul/Accumulation.lean writes the module of the passes, which no
# theorem covers.  ACCUM_ARGS passes options such as reps=7 sizes=256,512 cores=5,0.  Needs uv,
# taskset when cores are given, and the Wasmtime host.
linalginflatedmatmul-accumulation: emit-liblinalginflatedmatmul emit-liblinalginflatedmidrad emit-liblinalg64
	mkdir -p build/verified
	$(LEAN) tests/linalginflatedmatmul/Accumulation.lean
	uv run tests/linalginflatedmatmul/accumulation.py build/tools/leanexe-wasmtime-host \
	  build/verified/accumulation.wasm build/verified/liblinalginflatedmatmul.wasm \
	  build/verified/liblinalginflatedmidrad.wasm build/verified/liblinalg64.wasm $(ACCUM_ARGS)

# The networks of liblinalgtanhnet in Wasmtime on point inputs through depth: every accepted box
# contains an enclosure of the exact network output that integer arithmetic computes, and the widths
# of the boxes and their growth per layer for each affine method, which no theorem covers.
# DEPTH_ARGS passes options such as sizes=4,16 depth=16 seed=2.  Needs uv and the Wasmtime host.
linalgtanhnet: emit-liblinalgtanhnet
	uv run tests/linalgtanhnet/depth.py build/tools/leanexe-wasmtime-host \
	  build/verified/liblinalgtanhnet.wasm $(DEPTH_ARGS)

# The conjunction program's intervals in native Lean contain the probabilities that mpmath
# computes at 50 digits.  Needs uv.
conjunction:
	$(BIN)/verified-cases-conjunction --bits | uv run tests/conjunction/reference.py /dev/stdin
	$(BIN)/verified-cases-conjunction --message | uv run tests/conjunction/message.py /dev/stdin

# Talos on the WebAssembly testsuite gives the outcomes of the report that Talos commits.  Needs
# wasm-tools at the version of .wasm-tools-version and the submodule vendor/testsuite of
# WasmInterpreterLean.
talos:
	cd .lake/packages/WasmInterpreterLean && \
	  interpreter/.lake/build/bin/testsuite --report | diff testsuite_report.txt -

# Modules run in Talos against the scripted WASI host.
script-host:
	$(LEAN) --run tests/wasi/ScriptHost.lean

# The slew module's edgeOk on 100,000 edges in one Wasmtime session against native Lean, with every
# block released.  Needs the Wasmtime host.
slew-edges: emit-slew
	mkdir -p build/slew
	$(LEAN) --run tests/TestSupport/Slew/EdgesMain.lean build/slew/script build/slew/expected
	build/tools/leanexe-wasmtime-host session build/verified/slew.wasm <build/slew/script >build/slew/output
	grep -x 'results [01]' build/slew/output | diff build/slew/expected -
	tail -n 1 build/slew/output | awk '$$2 != $$3 { exit 1 }'

# The Isla proofs, a module to a target, elaborated from source because Lake does not track the
# trace files that isla_trace% reads, with only the three standard axioms.
isla: $(ISLA:%=isla-%)
m7-isla: $(M7ISLA:%=m7-isla-%)
rv32-isla: $(RV32ISLA:%=rv32-isla-%)
$(ISLA:%=isla-%): isla-%:
	tests/axioms.sh tests/TestSupport/A64/Isla/$*.lean
$(M7ISLA:%=m7-isla-%): m7-isla-%:
	tests/axioms.sh tests/TestSupport/M7/Isla/$*.lean
$(RV32ISLA:%=rv32-isla-%): rv32-isla-%:
	tests/axioms.sh tests/TestSupport/RV32/Isla/$*.lean

# The running-sum applications: their arithmetic and streams in native Lean, their modules in
# Talos with a scripted host, the native executables and the modules in Wasmtime on the case
# corpora, and replies before the end of the input.  Need wasm-tools, uv, and the Wasmtime host.
running-sum:
	mkdir -p build/running-sum
	$(LEAN) --run tests/running-sum/Arithmetic.lean
	$(LEAN) --run tests/running-sum/Stream.lean
	$(LEAN) --run tests/running-sum/Talos.lean
	$(LEAN) --run tests/running-sum/Cases.lean build/running-sum
	$(LEAN) --run tools/Emit.lean Demos.RunningSum.Module Demos.RunningSum.module build/running-sum/sum.wasm
	wasm-tools validate build/running-sum/sum.wasm
	printf '1\n2\n' >build/running-sum/write.input
	tests/wasi/streams.sh $(BIN)/running-sum-native build/running-sum/sum.wasm build/running-sum
	uv run tests/running-sum/interactive.py $(BIN)/running-sum-native build/running-sum/sum.wasm 12 7 27
running-sumfp:
	mkdir -p build/running-sumfp
	$(LEAN) --run tests/running-sumfp/Numbers.lean
	$(LEAN) --run tests/running-sumfp/Stream.lean
	$(LEAN) --run tests/running-sumfp/Talos.lean
	$(LEAN) --run tests/running-sumfp/Cases.lean build/running-sumfp
	$(LEAN) --run tools/Emit.lean Demos.RunningSumFp.Module Demos.RunningSumFp.module build/running-sumfp/sumfp.wasm
	wasm-tools validate build/running-sumfp/sumfp.wasm
	printf '1\n2\n' >build/running-sumfp/write.input
	tests/wasi/streams.sh $(BIN)/running-sumfp-native build/running-sumfp/sumfp.wasm build/running-sumfp
	uv run tests/running-sum/interactive.py $(BIN)/running-sumfp-native build/running-sumfp/sumfp.wasm 1.2e1 7e0 2.7e1

# The pump leak posterior: pump-build builds its proofs, its WebAssembly kernel, and its command
# without the rest of make build, and pump runs the command on the sample and against exact
# fractions at every prefix and the emitted kernel against exact fractions.  pump needs uv,
# wasm-tools, and Node.
pump-build:
	lake -R -K leanThreads=1 build Demos.Pump.Soundness Demos.Pump.Compiled pump-posterior
pump:
	mkdir -p build/pump
	$(BIN)/pump-posterior <Demos/Pump/example.csv | cmp - <(printf '0.1818\n0.7273\n0.4000\n')
	uv run tests/pump/check.py $(BIN)/pump-posterior
	$(LEAN) --run tools/Emit.lean Demos.Pump.Compiled Demos.Pump.compiled.module build/pump/pump.wasm
	wasm-tools validate build/pump/pump.wasm
	node tests/pump/wasm.mjs build/pump/pump.wasm

# The WASI process example writes ABC and exits with status 0.  Needs wasm-tools and the Wasmtime
# host.
wasi-process:
	mkdir -p build/wasi
	$(LEAN) --run tools/Emit.lean Verified.Examples.WasiProcess Verified.Examples.WasiProcess.module build/wasi/process.wasm
	wasm-tools validate build/wasi/process.wasm
	build/tools/leanexe-wasmtime-host --stdin-file /dev/null --stdout-file build/wasi/process.out \
	  --control-file build/wasi/process.control run build/wasi/process.wasm
	printf ABC | cmp - build/wasi/process.out
	echo 'wasi-exit 0' | cmp - build/wasi/process.control

# The order book's program against its specification and the Python reference, then its WASI
# process.  Need uv, wasm-tools, and the Wasmtime host.
orderbook:
	tests/orderbook/run.sh
	tests/orderbook/process.sh

# Pair the two placement sweeps on the same AArch64 host and revision.
native-placements:
	uv run tests/native/placements.py

# Exercise the build, case and coverage drivers with uv, Node and wasm-tools.
runner-check:
	node --test tests/verified/coverage.test.mjs tests/verified/optimized.test.mjs
	uv run clightn/target_test.py
	uv run tests/baremetal/esp32_negative_test.py
	uv run tests/native/placements_test.py
	uv run tests/burgers/status_test.py
	uv run tests/verified/runner_test.py

# The registered modules translated to C and compiled with CompCert, on the cases of `cases` and
# `module-cases`; native-verified-NAME does it for one module on its cases, and
# native-aligned-verified for every module with the translation that omits the alignment test of
# load64 and store64.  Need uv, CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
native-verified: case-lines module-case-lines
	rm -f build/native/verified/results.json
	tests/native/verified.sh build/native/verified <tests/verified/modules.txt
	uv run tests/verified/cases.py --native build/native/verified --complete \
	  --report build/native/verified/results.json <build/verified/cases.txt
	sed -n 's/^euler|//p' build/module-cases.txt | tests/verified/calls.sh build/native/verified/euler call
	sed -n 's/^shapes|//p' build/module-cases.txt | tests/verified/calls.sh build/native/verified/sums call
	$(LEAN) --run tests/gpt/Cases.lean 2>build/native/verified/gpt.err | \
	  tests/verified/calls.sh build/native/verified/gpt call
	! grep -v -x $(PANICS) build/native/verified/gpt.err
	uv run tests/linerating/linerating.py --native build/native/verified/linerating cases --random 500
native-aligned-verified: case-lines module-case-lines
	rm -f build/native/aligned-verified/results.json
	tests/native/verified.sh build/native/aligned-verified --aligned <tests/verified/modules.txt
	uv run tests/verified/cases.py --native build/native/aligned-verified --aligned --complete \
	  --report build/native/aligned-verified/results.json <build/verified/cases.txt
	sed -n 's/^euler|//p' build/module-cases.txt | tests/verified/calls.sh build/native/aligned-verified/euler call

# A real aligned build and an expected refusal in the same manifest. The second pass starts
# with an executable and export list under the refused name. Keep the suite's results intact.
.PHONY: native-aligned-smoke
native-aligned-smoke: module-case-lines
	d=$$(mktemp -d build/aligned-smoke.XXXXXXXX); trap 'rm -rf -- "$$d"' EXIT; \
	grep -E ':(euler|poly)$$' tests/verified/modules.txt >"$$d/modules"; \
	sed -n 's/^euler|//p' build/module-cases.txt >"$$d/cases"; \
	for pass in fresh populated; do \
	  if [[ $$pass == populated ]]; then \
	    cp "$$d/euler" "$$d/poly"; cp "$$d/euler.exports" "$$d/poly.exports"; \
	  fi; \
	  tests/native/verified.sh "$$d" --aligned <"$$d/modules"; \
	  grep -Fxq $$'poly\tskipped-no-alignment-proof\t4\t-' "$$d/outcomes.tsv"; \
	  grep -Fxq $$'euler\tbuilt\t0\t'"$$(sha256sum <"$$d/euler" | cut -d' ' -f1)" "$$d/outcomes.tsv"; \
	  test ! -e "$$d/poly" && test ! -e "$$d/poly.exports" || exit 1; \
	  tests/verified/calls.sh "$$d/euler" call <"$$d/cases"; \
	  echo "$$pass: $$(wc -l <"$$d/cases") Euler calls passed and poly refused"; \
	done
native-verified-euler native-verified-sums: native-verified-%: module-case-lines
	grep ':$*$$' tests/verified/modules.txt | tests/native/verified.sh build/native/verified
	sed -n 's/^$(if $(filter sums,$*),shapes,euler)|//p' build/module-cases.txt | \
	  tests/verified/calls.sh build/native/verified/$* call
native-verified-gpt:
	grep ':gpt$$' tests/verified/modules.txt | tests/native/verified.sh build/native/verified
	$(LEAN) --run tests/gpt/Cases.lean | tests/verified/calls.sh build/native/verified/gpt call
native-verified-linerating:
	grep ':linerating$$' tests/verified/modules.txt | tests/native/verified.sh build/native/verified
	uv run tests/linerating/linerating.py --native build/native/verified/linerating cases --random 500
$(patsubst %,native-verified-%,$(filter-out euler sums gpt linerating,$(VERIFIED))): native-verified-%: case-lines-%
	grep ':$*$$' tests/verified/modules.txt | tests/native/verified.sh build/native/verified
	awk -F'|' '$$1 == "$*"' build/verified/cases-$*.txt | uv run tests/verified/cases.py --native build/native/verified

# The aligned build of tests/native/aligned.sh, the translator end to end of tests/native/run.sh,
# and the byte examples in C on the byte cases.  Need CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
native-aligned:
	tests/native/aligned.sh
native-run:
	tests/native/run.sh
native-bytes:
	printf 'Verified.Examples.%s:Verified.Examples.%s.compiled.module:%s\n' Bytes Bytes bytes \
	  BytesSet BytesSet bytesset Literals Literals literals | tests/native/verified.sh build/native/bytes
	tests/wasi/bytecases.sh build/native/bytes/bytes <tests/wasi/bytes.tsv
	tests/wasi/bytecases.sh build/native/bytes/bytesset <tests/wasi/bytes-set.tsv
	tests/wasi/bytecases.sh build/native/bytes/literals <tests/wasi/literals.tsv

# Random C programs: the Lean copy of Clight against CompCert's interpreter, then against the Rocq
# evaluator proved sound for CompCert's semantics.  Match CLIGHT_ARCH (aarch64, x86_64 or arm) to
# CCOMP and COMPCERT_TREE.  Need coqc and a CompCert 3.18 tree with built proofs.
CLIGHT_ARCH ?= aarch64
native-clight:
	tests/native/clight.sh 7 300 $(CLIGHT_ARCH)
clight-rocq: native-clight
	tests/native/clight-rocq.sh build/native/clight/7 "$$COMPCERT_TREE"

# The bare-metal tests of tests/baremetal for AArch64 under QEMU's virt machine: the startup code,
# the programs with a generated main, the program with input, the controller programs, and the
# Images, and the calculator's program and Image.  ACCEL selects QEMU's accelerator.  Need CCOMP,
# CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 for AArch64, qemu-system-aarch64, nm, dtc, python3,
# Node, and the Wasmtime host.
BAREMETAL := run programs inputs ctl a64-images a64-uart
$(BAREMETAL:%=baremetal-%): baremetal-%:
	tests/baremetal/$*.sh
bignum-calc-bare bignum-calc-image: bignum-calc-%:
	tests/bignum-calc/$*.sh

# The cases of each registered module on bare metal, as tests/baremetal/verified.sh runs them;
# baremetal-verified-NAME runs those of one module.  Need uv besides.
baremetal-verified: $(VERIFIED:%=baremetal-verified-%)
$(VERIFIED:%=baremetal-verified-%): baremetal-verified-%: case-lines module-case-lines
	tests/baremetal/verified.sh $*

# On a host other than AArch64, A64_COMPCERT names a CompCert 3.18 tree configured for AArch64, whose
# ccomp, runtime, and clightgen the targets that build AArch64 code use in place of CCOMP,
# CCOMP_STDLIB, and CLIGHTGEN, which then name the host's CompCert for the native targets.
A64 := $(BAREMETAL:%=baremetal-%) bignum-calc-bare bignum-calc-image $(VERIFIED:%=baremetal-verified-%) \
  native-clight bignum-native a64-cosim
ifdef A64_COMPCERT
$(A64): export CCOMP = $(A64_COMPCERT)/ccomp
$(A64): export CCOMP_STDLIB = $(A64_COMPCERT)/runtime
$(A64): export CLIGHTGEN = $(A64_COMPCERT)/clightgen
endif

# Tests outside make check: tests/baremetal/m7.sh and req.sh run the C path's startup code and
# programs on QEMU's mps2-an500, m7-cosim.sh with SEED, PER_FORM, and DIV, a64-cosim.sh with SEED
# and PER_FORM, and rv32-cosim.sh with SEED and PER_FORM compare the Cortex-M7, AArch64, and RV32IM
# models with QEMU, rv32-gen.sh with SEED and N compares the RV32IM generator's code for the
# operand forms and udivmod64 with Lean's operations on QEMU and in the model, rv32-windows runs
# the RV32IM back end's echo, gateway, and CRC-32 step with areas of 1 and 5 pages in the model
# against native Lean, rv32-bounds runs its images for QEMU's sifive_e in the model against native
# Lean with each window against the static bound of its kind, rv32-pump and rv32-pumpwin run the
# pump's ESP32-C3 images in the model against exact fractions with tests/baremetal/pump_model.py and
# pumpwin_model.py, a64-fpvectors.sh with SEED and COUNT and a64-fpexhaust.sh with SAMPLE and TASKS
# compare the AArch64 floating-point forms with QEMU or the processor, and usart3.sh writes the C
# path's images for tests/baremetal/m7-board.sh.  m7, req, m7-cosim, and usart3 need CCOMP,
# CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 configured armv7m-eabihf, rv32-cosim and rv32-gen the
# riscv64-unknown-elf tools and qemu-system-riscv32, rv32-windows, rv32-bounds, rv32-pump, and
# rv32-pumpwin the built rv32-windows, the last two also uv, and each script's comment names the
# rest.
m7 req usart3:
	tests/baremetal/$@.sh
m7-cosim:
	tests/baremetal/m7-cosim.sh $(SEED) $(PER_FORM) $(DIV)
a64-cosim:
	tests/baremetal/a64-cosim.sh $(SEED) $(PER_FORM)
rv32-cosim:
	tests/baremetal/rv32-cosim.sh $(SEED) $(PER_FORM)
rv32-gen:
	tests/baremetal/rv32-gen.sh $(SEED) $(N)
rv32-windows:
	lake env $(BIN)/rv32-windows echo
	lake env $(BIN)/rv32-windows gateway
	lake env $(BIN)/rv32-windows crc 1
	lake env $(BIN)/rv32-windows crc 5
rv32-bounds:
	lake env $(BIN)/rv32-windows bounds
rv32-pump:
	uv run tests/baremetal/pump_model.py
rv32-pumpwin:
	uv run tests/baremetal/pumpwin_model.py

# The ESP32-C3 board's images and their runs.  esp32-images, on a host with Lean, writes with the
# built rv32-windows the images of the echo, the integer sum, the pump, the pump with its counts at
# the line bound, and the sliding-window pump to build/baremetal/rv32-esp32c3, each with its
# SHA-256 in NAME.bin.sha256.  esp32-board-TEST, on the host with the board, runs
# tests/baremetal/esp32c3-board.sh TEST, which checks the image's SHA-256, writes it to the board,
# resets the board, and checks UART0 against the test's Python reference, and esp32-board runs every
# test in turn, the sliding-window pump last, which keeps running.  They need ESP32_JTAG and
# ESP32_UART, and the script's comment names the options and the tools.
ESP32IMG := echo-esp32c3 int-sram-esp32c3 pump-esp32c3 pump-bound-esp32c3 pumpwin-esp32c3
ESP32BOARD := echo int pump-run pump-burst pump-invalid pump-bound pumpwin
ifeq ($(ESP32_INTERPRET),1)
ESP32_WRITER := lean -j1 --run tests/baremetal/RunWindows.lean
else
ESP32_WRITER := $(BIN)/rv32-windows
endif
esp32-images:
	mkdir -p build/baremetal/rv32-esp32c3
	rm -f build/baremetal/rv32-esp32c3/mutations.json
	for n in $(ESP32IMG); do \
	  lake env $(ESP32_WRITER) image $$n build/baremetal/rv32-esp32c3/$$n.bin && \
	  (cd build/baremetal/rv32-esp32c3 && sha256sum $$n.bin > $$n.bin.sha256) || exit 1; \
	done
# Check the files in their image directory. No board or flashing tools are needed.
esp32-file-theorems: checked-imports esp32-images
	tests/axioms.sh tests/TestSupport/RV32/Esp32c3File.lean build/baremetal/rv32-esp32c3
	tests/axioms.sh tests/TestSupport/RV32/IntFile.lean build/baremetal/rv32-esp32c3
	tests/axioms.sh tests/TestSupport/RV32/PumpWinFile.lean build/baremetal/rv32-esp32c3
esp32-file-negative: esp32-file-theorems
	uv run tests/baremetal/esp32-file-negative.py
# Focused diagnosis on existing images. This does not discharge the file or board theorems.
.PHONY: esp32-tail-negative
esp32-tail-negative: checked-imports
	uv run tests/baremetal/esp32-file-negative.py --tails
esp32-board:
	for t in $(ESP32BOARD); do $(MAKE) esp32-board-$$t || exit 1; done
$(ESP32BOARD:%=esp32-board-%): esp32-board-%:
	tests/baremetal/esp32c3-board.sh $*
a64-fpvectors:
	tests/baremetal/a64-fpvectors.sh $(SEED) $(COUNT)
a64-fpexhaust:
	tests/baremetal/a64-fpexhaust.sh $(SAMPLE) $(TASKS)

# The Cortex-M7 back end's Images on QEMU's mps2-an500 and the kernel's checks of its board Images.
# Need qemu-system-arm, uv, and for m7-qemu-gateway SERIES, the minute series that "Running the
# gateway" in Demos/Energy/README.md prepares.
M7 := echo gateway crc sha signed delim bms
M7BOARD := echo gateway area crc sha sha-ovrdis signed delim bms
m7-qemu: $(M7:%=m7-qemu-%)
m7-board: $(M7BOARD:%=m7-board-%)
$(M7:%=m7-qemu-%): m7-qemu-%:
	tests/baremetal/m7-qemu.sh $*
$(M7BOARD:%=m7-board-%): m7-board-%:
	tests/baremetal/m7-board-check.sh $*

# The RV32IM back end's images on QEMU's sifive_e: the kernel's check of the image's file for the
# echo, the signed step, and the echo of records, then the run with UART0 on a socket and the
# step's far end.  Need qemu-system-riscv32, uv, and the built rv32-windows, for rv32-qemu-gateway
# SERIES, the minute series that "Running the gateway" in Demos/Energy/README.md prepares, and the
# built native-bare, and for rv32-qemu-bms the built bms-replay.
RV32Q := echo signed delim gateway bms
rv32-qemu: $(RV32Q:%=rv32-qemu-%)
$(RV32Q:%=rv32-qemu-%): rv32-qemu-%:
	tests/baremetal/rv32-qemu.sh $*

# The WASI layer's checks that elaborate, the decoder tests with only the three standard
# axioms, and the axiom files of tests/wasi, each of which fails to elaborate when a theorem it names
# is missing or uses another axiom.
wasi-checks:
	$(LEAN) tests/wasi/ReflectionNames.lean
	$(LEAN) tests/wasi/Validity.lean
	$(LEAN) --run tests/wasi/Interpreter.lean
	$(LEAN) tests/wasi/HandleCheck.lean
	$(LEAN) tests/wasi/PollLayout.lean
	$(LEAN) tests/wasi/Code.lean
	$(LEAN) tests/wasi/ExitModel.lean
	$(LEAN) tests/wasi/Bytes.lean
	$(LEAN) tests/wasi/Literals.lean
	tests/axioms.sh tests/decoder/TableProfile.lean
	tests/axioms.sh tests/decoder/Simd.lean
	for f in tests/wasi/*Axioms.lean tests/wasi/SysInputs.lean tests/wasi/SysEnviron.lean; do $(LEAN) $$f; done

# Focused checked build for the memory pass and the examples used below.
# Like make build, reset any previous fast configuration before importing proofs.
MEM_LINES := Verified.Examples.Lines.Choice Verified.Examples.Lines.Histogram
MEM_MODULES := LeanExe.Optimization.Validate Verified.Examples.MemoryLoop Verified.Memory.Correct Verified.Examples.Loops \
  Demos.Drone.Verified Library.Numerics.Arithmetic.Gcd.Compiled LeanExe.Pipeline.FileBytes \
  LeanExe.M7.Gen LeanExe.M7.Div LeanExe.A64.Gen LeanExe.Encoding
.PHONY: mem-verify
mem-verify:
	lake -R -K leanThreads=1 build $(MEM_MODULES) $(MEM_LINES)
	$(MAKE) mem-lines
	# Keep the demo cores and native backends out of each other's axiom walks.
	$(MAKE) axioms-modules AUDIT_MODULES="$(MEM_LINES)"
	$(MAKE) axioms-modules AUDIT_MODULES="$(MEM_MODULES)"
	$(MAKE) mem-lengths mem-literals mem-closed mem-arm

# A caller and its writer change together. Run the pass on the pure core
# in memory, then on a file, and verify both calls against the existing specs.
.PHONY: mem-lines
mem-lines:
	mkdir -p build/mem-lines
	lake env tests/verified/checked-env.sh lean -j1 --run tests/memory/LineInputs.lean
	for name in histogram choice; do \
	  stem=build/mem-lines/$$name; \
	  wasm-tools validate $$stem-source.wasm; \
	  rm -f $$stem.wasm; \
	  lake env tests/verified/checked-env.sh lean -j1 --run tools/MemLines.lean $$name $$stem-source.wasm $$stem.wasm; \
	  wasm-tools validate $$stem.wasm; \
	  cmp $$stem-memory.wasm $$stem.wasm; \
	done
	node tests/memory/lines.mjs build/mem-lines
	tests/axioms.sh tests/memory/Lines.lean

# Compile all supported lengths through the Wasm generator and check the resulting bytes.
.PHONY: mem-lengths
mem-lengths:
	mkdir -p build/mem-lengths
	lake env tests/verified/checked-env.sh lean -j1 --run tests/memory/Lengths.lean
	for n in 1 2 3 4 5 6 7 8; do \
	  wasm-tools validate build/mem-lengths/$$n-source.wasm; \
	  wasm-tools validate build/mem-lengths/$$n.wasm; \
	done
	node tests/memory/packed.mjs build/mem-lengths

# Literal allocation elimination on a compiler-produced file. Needs Node and wasm-tools.
.PHONY: mem-literals
mem-literals:
	mkdir -p build/mem
	tests/axioms.sh tests/memory/Literals.lean
	$(LEAN) --run tools/Emit.lean Verified.Examples.Literals Verified.Examples.Literals.compiled.module build/mem/input.wasm
	rm -f build/mem/optimized.wasm
	$(LEAN) --run tools/Mem.lean --leanexe-values lookup build/mem/input.wasm build/mem/optimized.wasm
	wasm-tools validate build/mem/optimized.wasm
	node tests/memory/lookup.mjs build/mem/input.wasm build/mem/optimized.wasm

# Closed scalar entries. Standalone fixtures need Node only. The file checks
# use a checked Lean build, Node and wasm-tools.
.PHONY: mem-standalone mem-closed
mem-standalone:
	node tests/memory/fixtures.mjs
	node tests/memory/packed.mjs

mem-closed: mem-standalone
	tests/axioms.sh tests/memory/Pass.lean
	mkdir -p build/mem-closed
	$(LEAN) --run tools/Emit.lean Demos.Drone.Verified Demos.Drone.Verified.compiled.module build/mem-closed/ceilSqrt-source.wasm
	$(LEAN) --run tools/Emit.lean Library.Numerics.Arithmetic.Gcd.Compiled Library.Numerics.Arithmetic.Gcd.compiled.module build/mem-closed/gcd-source.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.Loops Verified.Examples.Loops.compiled.module build/mem-closed/fib-source.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.Literals Verified.Examples.Literals.compiled.module build/mem-closed/literals.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.MemoryLoop Verified.Examples.MemoryLoop.compiled.module build/mem-closed/loop-source.wasm
	rm -f build/mem-closed/ceilSqrt.wasm build/mem-closed/gcd.wasm build/mem-closed/fib.wasm build/mem-closed/loop.wasm
	for name in ceilSqrt gcd fib; do \
	  $(LEAN) --run tools/Mem.lean --close $$name build/mem-closed/$$name-source.wasm build/mem-closed/$$name.wasm; \
	done
	$(LEAN) --run tools/Mem.lean --pack-loop loop build/mem-closed/literals.wasm build/mem-closed/loop.wasm
	rm -f build/mem-closed/packed.wasm
	$(LEAN) --run tools/CloseLiteralLoop.lean build/mem-closed/loop.wasm build/mem-closed/packed.wasm
	wasm-tools validate build/mem-closed/packed.wasm
	for name in ceilSqrt gcd fib loop; do wasm-tools validate build/mem-closed/$$name.wasm; done
	node tests/memory/closed.mjs build/mem-closed
	tests/axioms.sh tests/memory/Closed.lean

# First check the input artifacts, then certify the optimizer's actual output.
# The same mem-opt recipe is shared by make check and the focused build.
.PHONY: opt-verify mem-opt opt-stages
opt-verify: OPT_MODULES := Verified.Examples.Lines.Optimize LeanExe.Optimization.Profile
opt-verify:
	lake -R -K leanThreads=1 build $(MEM_MODULES) $(OPT_MODULES)
	$(MAKE) axioms-modules AUDIT_MODULES="$(OPT_MODULES)"
	$(MAKE) mem-opt

OPT_FILES := choice histogram drone ceilSqrt gcd fib loop
mem-opt: mem-lines mem-closed
	tests/axioms.sh tests/memory/Peepholes.lean
	tests/axioms.sh tests/memory/Intervals.lean
	tests/axioms.sh tests/memory/IntegerCalls.lean
	tests/axioms.sh tests/memory/Alias.lean
	mkdir -p build/mem-opt
	rm -f $(OPT_FILES:%=build/mem-opt/%.wasm)
	lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean \
	  build/mem-lines/choice.wasm build/mem-opt/choice.wasm \
	  build/mem-lines/histogram.wasm build/mem-opt/histogram.wasm \
	  build/mem-closed/ceilSqrt-source.wasm build/mem-opt/drone.wasm \
	  $(foreach name,ceilSqrt gcd fib loop,build/mem-closed/$(name).wasm build/mem-opt/$(name).wasm)
	for name in $(OPT_FILES); do wasm-tools validate build/mem-opt/$$name.wasm; done
	$(MAKE) opt-stages
	lake env tests/verified/checked-env.sh lean -j1 --run tests/memory/OptimizeInputs.lean
	lake env tests/verified/checked-env.sh lean -j1 --run tests/memory/OptimizedBackends.lean
	node tests/memory/optimized.mjs build/mem-closed build/mem-lines build/mem-opt
	node tests/memory/lines.mjs build/mem-lines build/mem-opt
	tests/axioms.sh tests/memory/OptimizedDrone.lean
	tests/axioms.sh tests/memory/OptimizedLines.lean
	tests/axioms.sh tests/memory/OptimizedScalar.lean

# Compare cumulative passes with the local rewrites emitted by mem-opt.
opt-stages:
	set -e; for stage in bounds loops ranges advanced alias smallest; do \
	  d=build/mem-$$stage; mkdir -p $$d; \
	  rm -f $$d/choice.wasm $$d/histogram.wasm $$d/drone.wasm; \
	  lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean --$$stage \
	    build/mem-lines/choice.wasm $$d/choice.wasm \
	    build/mem-lines/histogram.wasm $$d/histogram.wasm \
	    build/mem-closed/ceilSqrt-source.wasm $$d/drone.wasm; \
	  for name in choice histogram drone; do wasm-tools validate $$d/$$name.wasm; done; \
	done
	node tests/memory/advanced.mjs build
	node tests/memory/range-loads.mjs build
	node tests/memory/aliases.mjs build
	node tests/memory/optimized.mjs build/mem-closed build/mem-lines build/mem-opt build/mem-advanced
	node tests/memory/optimized.mjs build/mem-closed build/mem-lines build/mem-opt build/mem-smallest
	node tests/memory/lines.mjs build/mem-lines build/mem-advanced
	node tests/memory/optimized.mjs build/mem-closed build/mem-lines build/mem-opt build/mem-alias
	node tests/memory/lines.mjs build/mem-lines build/mem-alias

# In-memory Arm lowering, then an optional x86-64 Linux compile/link/run.
# The x86 target needs the separate Rattle workspace and a native C compiler.
.PHONY: mem-arm mem-x86
mem-arm:
	$(LEAN) --run tests/memory/Backends.lean

mem-x86: mem-closed
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object
	$(X86_LEAN) --run x86/Compile.lean build/mem-closed/loop.wasm build/mem-closed/loop.o
	$(X86_CC) x86/native.c x86/invoke.c build/mem-closed/loop.o -o build/mem-closed/loop-x86
	result=$$(build/mem-closed/loop-x86 loop 4096) && test "$$result" = 436865

# The byte examples' modules, validated by wasm-tools, in Wasmtime on the byte cases.  Need
# wasm-tools and the Wasmtime host.
wasi-bytes:
	mkdir -p build/wasi
	$(LEAN) --run tools/Emit.lean Verified.Examples.Bytes Verified.Examples.Bytes.compiled.module build/wasi/bytes.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.BytesSet Verified.Examples.BytesSet.compiled.module build/wasi/bytes-set.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.Literals Verified.Examples.Literals.compiled.module build/wasi/literals.wasm
	wasm-tools validate build/wasi/bytes.wasm
	wasm-tools validate build/wasi/bytes-set.wasm
	wasm-tools validate build/wasi/literals.wasm
	tests/wasi/bytecases.sh build/tools/leanexe-wasmtime-host build/wasi/bytes.wasm <tests/wasi/bytes.tsv
	tests/wasi/bytecases.sh build/tools/leanexe-wasmtime-host build/wasi/bytes-set.wasm <tests/wasi/bytes-set.tsv
	tests/wasi/bytecases.sh build/tools/leanexe-wasmtime-host build/wasi/literals.wasm <tests/wasi/literals.tsv

# The Linux tests of tests/linux, on an AArch64 Linux host: the call layer, the ELF executables, and
# the WASI executables.  Need uv, a C compiler, qemu-aarch64, strace, wasm-tools, and the Wasmtime
# host.
LINUX := sys-run a64-elf a64-wasi a64-wasi-preopen a64-wasi-files
$(LINUX:%=linux-%): linux-%:
	tests/linux/$*.sh
linux-a64-wasi-clocks:
	uv run tests/linux/a64-wasi.py clocks

# The WASI tests of tests/wasi in the Wasmtime host.  Need uv, wasm-tools, and the Wasmtime host.
WASI := sys readall sys-example
$(WASI:%=wasi-%): wasi-%:
	tests/wasi/$*-run.sh
wasi-host: wasi-bytes
	tests/wasi/host.sh

# The demos' commands: the reviewed specifications against their hashes, the theorems of
# tests/DEMO/Axioms.lean, the modules and their AArch64 Linux executables, and their runs in
# tests/demos.py.  Need an AArch64 Linux host, uv, wasm-tools, qemu-aarch64, strace, prlimit, and the
# Wasmtime host.
random-histogram:
	sha256sum --quiet -c Demos/RandomHistogram/spec.sha256
	$(LEAN) tests/random-histogram/Axioms.lean
	mkdir -p build/random-histogram
	$(LEAN) --run tools/Emit.lean Demos.RandomHistogram.Command Demos.RandomHistogram.command.module build/random-histogram/command.wasm
	wasm-tools validate build/random-histogram/command.wasm
	lake env $(BIN)/a64-wasi wasm build/random-histogram/command.wasm build/random-histogram/command.elf
	chmod +x build/random-histogram/command.elf
	uv run tests/demos.py histogram build/random-histogram
random-choice:
	sha256sum --quiet -c Demos/RandomChoice/spec.sha256
	sha256sum --quiet -c Demos/RandomChoice/picks.sha256
	$(LEAN) tests/random-choice/Axioms.lean
	mkdir -p build/random-choice
	$(LEAN) --run tools/Emit.lean Demos.RandomChoice.Command Demos.RandomChoice.command.module build/random-choice/command.wasm
	wasm-tools validate build/random-choice/command.wasm
	lake env $(BIN)/a64-wasi wasm build/random-choice/command.wasm build/random-choice/command.elf
	chmod +x build/random-choice/command.elf
	uv run tests/demos.py choice build/random-choice
manifest-check:
	sha256sum --quiet -c Demos/ManifestCheck/spec.sha256
	$(LEAN) tests/manifest-check/Axioms.lean
	rm -rf build/manifest-check
	mkdir -p build/manifest-check
	$(LEAN) --run tools/Emit.lean Demos.ManifestCheck.Command Demos.ManifestCheck.command.module build/manifest-check/command.wasm
	wasm-tools validate build/manifest-check/command.wasm
	lake env $(BIN)/a64-wasi wasm build/manifest-check/command.wasm build/manifest-check/command.elf
	chmod +x build/manifest-check/command.elf
	uv run tests/demos.py manifest build/manifest-check

# The bignum library's three modules against their specification and Lean functions in native Lean
# on the cases of tests/bignum/*check.mjs, then their C forms.  Need wasm-tools and Node, and for
# bignum-native CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
bignum: emit-bignum emit-bignum2 emit-bignum3
	mkdir -p build/bignum/second build/bignum/third
	node tests/bignum/check.mjs build/verified/bignum.wasm build/bignum/cases.txt build/bignum/module.txt build/bignum/calls.txt
	$(BIN)/bignum-lines build/bignum/cases.txt build/bignum/lean.txt
	cmp build/bignum/lean.txt build/bignum/module.txt
	node tests/bignum/second/check.mjs build/verified/bignum2.wasm build/verified/bignum.wasm build/bignum/second/cases.txt build/bignum/second/module.txt
	$(BIN)/bignum-second-lines build/bignum/second/cases.txt build/bignum/second/lean.txt
	cmp build/bignum/second/lean.txt build/bignum/second/module.txt
	node tests/bignum/third/check.mjs build/verified/bignum3.wasm build/verified/bignum.wasm build/bignum/third/cases.txt build/bignum/third/module.txt
	$(BIN)/bignum-third-lines build/bignum/third/cases.txt build/bignum/third/lean.txt 2>build/bignum/third/lean.err
	! grep -v -x $(PANICS) build/bignum/third/lean.err
	cmp build/bignum/third/lean.txt build/bignum/third/module.txt
bignum-native: bignum
	tests/bignum/native.sh

# The GPU kernels: WGSL on SwiftShader and llvmpipe, PTX on an NVIDIA GPU, and the PTX rounding
# instruction against C's nearbyintf on every binary32 input.  Need the Vulkan drivers, and for ptx
# and ptx-nearest the CUDA toolkit in CUDA_HOME and a GPU.
wgsl:
	tests/wgsl/emit.sh
	tests/wgsl/run.sh
ptx: build/tools/leanexe-cuda-host
	tests/ptx/run.sh
ptx-nearest:
	cc -std=c11 -O2 -Wall -Wextra -Werror -I$${CUDA_HOME:-/usr/local/cuda}/include tests/ptx/nearest.c -lcuda -lm \
	  -o build/ptx-nearest
	build/ptx-nearest

# GPT-2 of Demos/Gpt32 on small random models through the Lean driver of Demos/Gpt32/Generate.lean,
# each step's scores bit for bit against native Lean's step32 (tests/gpt32/VerifiedNative.lean):
# gpt32.wasm in the Wasm host of the browser page, the WGSL kernels on SwiftShader and llvmpipe, and
# the PTX kernels on the GPU.  Need wasm-tools, Node, the Vulkan drivers, and for gpt32-cuda a GPU.
gpt32-wasm: emit-gpt32
	mkdir -p build/gpt32-wasm
	LEANEXE_GPT32_WASM=$(CURDIR)/build/verified/gpt32.wasm $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/tests/gpt32/wasm-host.mjs $(CURDIR)/build/gpt32-wasm
gpt32-swiftshader:
	mkdir -p build/gpt32-swiftshader
	VK_ICD_FILENAMES=/usr/lib/chromium/vk_swiftshader_icd.json $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/build/tools/leanexe-webgpu-host $(CURDIR)/build/gpt32-swiftshader
gpt32-llvmpipe:
	mkdir -p build/gpt32-llvmpipe
	VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/build/tools/leanexe-webgpu-host $(CURDIR)/build/gpt32-llvmpipe
gpt32-cuda: build/tools/leanexe-cuda-host
	mkdir -p build/gpt32-cuda
	$(LEAN) --run tests/gpt32/VerifiedNative.lean ptx $(CURDIR)/build/tools/leanexe-cuda-host $(CURDIR)/build/gpt32-cuda

# The repository's layout, the links of its documents, and the entries of the knowledge base.  Need
# Node and git.
layout:
	tools/source-layout
doc-links:
	node tools/check-doc-links.mjs
	node --test tools/check-doc-links.test.mjs
vkb:
	$(LEAN) --run VKB/Check.lean

# The demos' results in native Lean against their oracles: orbit determination against 50-digit
# oracles, a two-body propagator, and Izzo's binary64 code; TRIAD and the q-method against mpmath at
# 50 digits; the assignment check, the chi-square programs, and the gate against models and mpmath;
# the passive-safety check against an integration of the Hill-Clohessy-Wiltshire equations; and the
# frames programs against their oracle.  Need uv.
orbit:
	uv run tests/orbit/reference.py $(BIN)/verified-cases-orbit
attitude:
	$(BIN)/verified-cases-attitude --bits >build/attitude-cases.txt
	uv run tests/attitude/reference.py build/attitude-cases.txt
attitude-q:
	$(BIN)/verified-cases-qmethod --bits >build/attitude-qcases.txt
	uv run tests/attitude/qreference.py build/attitude-qcases.txt
gate-assignment:
	$(BIN)/verified-cases-assignment --bits >build/gate-assignment-cases.txt
	uv run tests/gate/assignment.py build/gate-assignment-cases.txt
gate-distribution:
	$(BIN)/verified-cases-chisquare --bits >build/gate-distribution-cases.txt
	uv run tests/gate/distribution.py build/gate-distribution-cases.txt
gate:
	$(BIN)/verified-cases-gate --bits >build/gate-cases.txt
	uv run tests/gate/gate.py build/gate-cases.txt
passivesafety:
	$(BIN)/verified-cases-passivesafety --bits >build/passivesafety-cases.txt
	uv run tests/passivesafety/reference.py build/passivesafety-cases.txt
# The interval elementary functions of the module libelementary in Wasmtime against the exact
# ranges over their operands that mpmath computes at 60 digits, with the widths of the results.
# Needs uv and the Wasmtime host.
elementary: emit-libelementary
	$(BIN)/verified-cases-elementary >build/elementary-cases.txt
	uv run tests/elementary/oracle.py --jobs $(WORKERS) <build/elementary-cases.txt
frames:
	uv run tests/frames/oracle.py inputs >build/frames-inputs.txt
	$(BIN)/verified-cases-frames --serve <build/frames-inputs.txt >build/frames-results.txt
	uv run tests/frames/oracle.py check build/frames-results.txt

# The conjunction program in native Lean against published cases and the reference of
# tests/conjunction/reference.py, against the two-dimensional unit tests of NASA's CARA Analysis
# Tools, which conjunction-cara downloads at the commit that tests/conjunction/cara.py pins, and the
# errors' intervals against mpmath.  conjunction-sweep finds, for each input of the sweep, the least
# panel count at which each error function returns, which takes hours.  Need uv.
conjunction-benchmark:
	mkdir -p build/conjunction
	uv run tests/conjunction/benchmark.py inputs >build/conjunction/benchmark-inputs.txt
	$(BIN)/verified-cases-adaptive --evaluate build/conjunction/benchmark-inputs.txt >build/conjunction/benchmark-results.txt
	uv run tests/conjunction/benchmark.py check build/conjunction/benchmark-results.txt
conjunction-cara:
	mkdir -p build/conjunction
	uv run tests/conjunction/cara.py fetch build/conjunction/cara
	uv run tests/conjunction/cara.py inputs build/conjunction/cara >build/conjunction/cara-inputs.txt
	$(BIN)/verified-cases-adaptive --evaluate build/conjunction/cara-inputs.txt >build/conjunction/cara-results.txt
	uv run tests/conjunction/cara.py check build/conjunction/cara build/conjunction/cara-results.txt
conjunction-accuracy:
	mkdir -p build/conjunction
	$(BIN)/verified-cases-accuracy --bits >build/conjunction/accuracy-cases.txt
	$(BIN)/verified-cases-adaptive --bits >>build/conjunction/accuracy-cases.txt
	uv run tests/conjunction/accuracy.py build/conjunction/accuracy-cases.txt
conjunction-sweep:
	mkdir -p build/conjunction
	$(BIN)/verified-cases-adaptive --sweep >build/conjunction/sweep-cases.txt
	uv run tests/conjunction/accuracy.py build/conjunction/sweep-cases.txt

# Writes tests/drone/corpus.txt and tests/drone/cases.txt, the terrains of
# tests/drone/OracleDriver.lean with the reference compute of each and calls of the reference
# implementation's other functions, run natively from tests/drone/Reference.lean.
drone-oracle:
	mkdir -p build/drone
	cat tests/drone/Reference.lean tests/drone/OracleDriver.lean >build/drone/Oracle.lean
	$(LEAN) --run build/drone/Oracle.lean corpus >build/drone/corpus.txt
	$(LEAN) --run build/drone/Oracle.lean cases >build/drone/cases.txt
	cp build/drone/corpus.txt build/drone/cases.txt tests/drone/

# The tabulators of Demos/Rcv and Demos/Rcv/Maine translated to C and compiled with CompCert, the
# references of tests/baremetal/a64-rcv.sh.  Need CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
rcv-native:
	mkdir -p build/rcv/native
	lake env $(BIN)/native-verified build Demos.Rcv.Tabulate Demos.Rcv.TabulateProgram.compiled.module rcvTabulate build/rcv/native
	$(COMPCERT) -I hosts -Dmain=host_main -c hosts/native-host.c -o build/rcv/native/host.o
	$(COMPCERT) -I hosts '-DPROGRAM="rcv-tabulate-c"' -o build/rcv/native/rcv-tabulate-c build/rcv/native/rcvTabulate.o \
	  build/rcv/native/rcvTabulate_glue.c Demos/Rcv/tabulate.c build/rcv/native/host.o
rcv-maine-native:
	mkdir -p build/rcv/maine/native
	lake env $(BIN)/native-verified build Demos.Rcv.Maine.Tabulate Demos.Rcv.Maine.TabulateProgram.compiled.module rcvMaine \
	  build/rcv/maine/native
	$(COMPCERT) -I hosts -Dmain=host_main -c hosts/native-host.c -o build/rcv/maine/native/host.o
	$(COMPCERT) -I hosts '-DPROGRAM="rcv-maine-c"' -o build/rcv/maine/native/rcv-maine-c build/rcv/maine/native/rcvMaine.o \
	  build/rcv/maine/native/rcvMaine_glue.c Demos/Rcv/tabulate.c build/rcv/maine/native/host.o

# The encoders of LeanExe/A64/Encode.lean, LeanExe/M7/Encode.lean, and LeanExe/RV32/Encode.lean
# against the GNU assembler: the object of the samples holds no relocation, and the assembler's words
# of each sample are the encoder's and decode to the sample.  a64-encode needs as, objcopy, and
# readelf for AArch64, which AS, OBJCOPY, and READELF name, m7-encode the arm-none-eabi tools, and
# rv32-encode the riscv64-unknown-elf tools.
OBJCOPY ?= objcopy
READELF ?= readelf
a64-encode:
	mkdir -p build/a64-encode
	lake env $(BIN)/a64-encode gen build/a64-encode/samples.s
	$(AS) -o build/a64-encode/samples.o build/a64-encode/samples.s
	! $(READELF) -r build/a64-encode/samples.o | grep '^Relocation section'
	$(OBJCOPY) -O binary -j .text build/a64-encode/samples.o build/a64-encode/samples.bin
	lake env $(BIN)/a64-encode check build/a64-encode/samples.bin
m7-encode:
	mkdir -p build/m7-encode
	lake env $(BIN)/m7-encode gen build/m7-encode/samples.s
	arm-none-eabi-as -march=armv7e-m -mthumb -o build/m7-encode/samples.o build/m7-encode/samples.s
	! arm-none-eabi-readelf -r build/m7-encode/samples.o | grep '^Relocation section'
	arm-none-eabi-objcopy -O binary -j .text build/m7-encode/samples.o build/m7-encode/samples.bin
	lake env $(BIN)/m7-encode check build/m7-encode/samples.bin
rv32-encode:
	mkdir -p build/rv32-encode
	lake env $(BIN)/rv32-encode gen build/rv32-encode/samples.s
	riscv64-unknown-elf-as -march=rv32im_zifencei -mabi=ilp32 -o build/rv32-encode/samples.o build/rv32-encode/samples.s
	! riscv64-unknown-elf-readelf -r build/rv32-encode/samples.o | grep '^Relocation section'
	riscv64-unknown-elf-objcopy -O binary -j .text build/rv32-encode/samples.o build/rv32-encode/samples.bin
	lake env $(BIN)/rv32-encode check build/rv32-encode/samples.bin

# The Python mirror of the delimited framing, tests/baremetal/delim_frame.py, against the Lean
# definitions of LeanExe/Requests/Delimited.lean and the echo of records of
# tests/TestSupport/M7/Delim.lean, on 2,000 cases of each kind from the seed 20261109, and the
# mirror's encodings of the two records of section 5.8 of the BMS design against its wire bytes.
# Needs uv.
delim-mirror:
	mkdir -p build/delim-mirror
	uv run tests/baremetal/delim_frame.py gen 20261109 2000 build/delim-mirror/cases
	$(LEAN) --run tests/baremetal/DelimMirror.lean build/delim-mirror/cases build/delim-mirror/lean
	uv run tests/baremetal/delim_frame.py check build/delim-mirror/cases build/delim-mirror/lean

# The kernel's checks of the Cortex-M7 code of the echo, the gateway, the CRC-32 step, and the
# SHA-256 step: m7-windows image writes the bytes that LeanExe/M7/Gen.lean generates for
# usart3Tick, gwTickUsart3, crcUsart3Tick, and shaUsart3Tick, and each file module, elaborated in
# their directory, proves that its file holds them, the gateway's in parts.
m7-image:
	mkdir -p build/baremetal/m7-image
	lake env $(BIN)/m7-windows image echo-usart3 build/baremetal/m7-image/echo-usart3.bin
	lake env $(BIN)/m7-windows image gateway-usart3 build/baremetal/m7-image/gateway-usart3.bin
	lake env $(BIN)/m7-windows image crc-usart3 build/baremetal/m7-image/crc-usart3.bin
	lake env $(BIN)/m7-windows image sha-usart3 build/baremetal/m7-image/sha-usart3.bin
	tests/axioms.sh tests/TestSupport/M7/ImageFile.lean build/baremetal/m7-image
	tests/axioms.sh tests/TestSupport/M7/GwImageFile.lean build/baremetal/m7-image
	tests/axioms.sh tests/TestSupport/M7/CrcImageFile.lean build/baremetal/m7-image
	tests/axioms.sh tests/TestSupport/M7/ShaImageFile.lean build/baremetal/m7-image

# The Rocq files of rocq/ and the reference semantics N of clightn/, with its planted errors,
# against the CompCert 3.18 tree COMPCERT_TREE, whose proofs are built. N fixes the AArch64
# floating-point equations, so clightn requires an AArch64 tree. Need coqc and uv.
rocq:
	rocq/check.sh $(COMPCERT_TREE)
clightn:
	uv run clightn/check.py --mutations $(COMPCERT_TREE)

# The board's other images and its checks that need Lean, for tests/baremetal/m7-board.sh on the
# host with the board.  m7-board-dwt writes the measurement images of the echo, the gateway, the
# CRC-32 and SHA-256 steps, the BMS step, and udivmod64 and UDIV, which no theorem covers, and
# m7-board-diag the diagnostic image of tests/TestSupport/M7/Diag.lean.  m7-board-cosim-image
# writes cosim.bin, PER_FORM cases of each form from the seed SEED and the fixed cases, without
# them when SEEDED is seeded, with the results' layout in cosim.layout, and m7-board-cosim-check
# checks the board's results against the model and requires the model with ADC's carry in replaced
# by 0 to differ on an ADC case.  m7-board-compare requires the gateway's output records
# RECORDS.out to equal native-bare gateway-run's on RECORDS.in, and m7-board-replay checks the BMS
# step's logs PREFIX against the machine of Demos/Bms/Spec.lean.
M7B := build/baremetal/m7-board
m7-board-dwt:
	mkdir -p $(M7B)
	lake env $(BIN)/m7-windows board-dwt $(M7B)/echo-dwt.bin
	lake env $(BIN)/m7-windows gateway-dwt $(M7B)/gateway-dwt.bin
	lake env $(BIN)/m7-windows crc-dwt $(M7B)/crc-dwt.bin
	lake env $(BIN)/m7-windows sha-dwt $(M7B)/sha-dwt.bin
	lake env $(BIN)/m7-windows bms-dwt $(M7B)/bms-dwt.bin
	lake env $(BIN)/m7-windows div-dwt $(M7B)/div-dwt.bin
m7-board-diag:
	mkdir -p $(M7B)
	lake env $(BIN)/m7-windows diag $(M7B)/diag.bin
m7-board-cosim-image:
	mkdir -p $(M7B)
	lake env $(BIN)/m7-cosim board $(SEED) $(PER_FORM) $(M7B)/cosim.bin $(SEEDED) >$(M7B)/cosim.layout
m7-board-cosim-check:
	lake env $(BIN)/m7-cosim board-check $(SEED) $(PER_FORM) $(M7B)/cosim.results $(SEEDED)
	! lake env $(BIN)/m7-cosim board-check $(SEED) $(PER_FORM) $(M7B)/cosim.results $(SEEDED) adc-carry >$(M7B)/cosim.mutant
	grep '^m7-cosim: differing cases by form: .*adcReg [1-9]' $(M7B)/cosim.mutant
m7-board-compare:
	lake env $(BIN)/native-bare gateway-run $(RECORDS).in $(RECORDS).lean
	cmp $(RECORDS).out $(RECORDS).lean
m7-board-replay:
	lake env $(BIN)/bms-replay $(PREFIX)

# The hash functions' transcriptions and programs on the vectors of data/hashing: NIST's CAVP
# vectors of SHA-3, SHAKE, and SHA-2, the CRC-32 and CRC-32C vectors of zlib and the Linux kernel,
# the SipHash vectors of its reference implementation and OpenSSL, the XXH64 vectors of xxHash's
# sanity test, and the HMAC cases of RFC 4231.  The SHA-3 transcription takes up to 18 minutes for
# each function, so sha3-vectors-NAME checks one function.
SHA3 := SHA3_224 SHA3_256 SHA3_384 SHA3_512 SHAKE128 SHAKE256
references: $(SHA3:%=sha3-vectors-%)
	lake env $(BIN)/sha2-vectors
	lake env $(BIN)/hmac-vectors
	lake env $(BIN)/crc-vectors
	lake env $(BIN)/siphash-vectors
	lake env $(BIN)/xxhash64-vectors
$(SHA3:%=sha3-vectors-%): sha3-vectors-%:
	lake env $(BIN)/sha3-vectors --only $*

# The hosts of hosts/, built against Wasmtime 44.0.0's C API and wgpu-native 29.0.1.1, which the
# rules below download from their releases, each archive with its pinned SHA-256, and, for
# leanexe-cuda-host, against the CUDA toolkit of CUDA_HOME, /usr/local/cuda unless set.  Need curl,
# unzip, and a C compiler.
ARCH := $(shell uname -m)
WASMTIME := build/tools/wasmtime/wasmtime-v44.0.0-$(ARCH)-linux-c-api
WGPU := build/tools/wgpu-native/v29.0.1.1-linux-$(ARCH)
WASMTIME_SHA256_aarch64 := 6f1fb604f6d3f307f2d093bdc18e9781c85692e17c2360f5975875817adc34ab
WASMTIME_SHA256_x86_64 := e193aa35338637d84f172323a909cebb907c14c55b5a4b5bdbf89f5cd0b89c81
WGPU_SHA256_aarch64 := 015fcdf1dbae82e614a783cc38017e5399ae0927a889fe9b69c9b664bc61b47a
WGPU_SHA256_x86_64 := 95a4d90c071005a98d03eab348beaa6b07e16eb00d1dcdb9f8348f75eb97ec5a
$(WASMTIME):
	mkdir -p build/tools/wasmtime
	curl -fsSL -o $@.tar.xz https://github.com/bytecodealliance/wasmtime/releases/download/v44.0.0/$(notdir $@).tar.xz
	echo '$(WASMTIME_SHA256_$(ARCH))  $@.tar.xz' | sha256sum -c -
	mkdir -p $@.part
	tar -C $@.part --strip-components=1 -xf $@.tar.xz
	mv $@.part $@
$(WGPU):
	mkdir -p build/tools/wgpu-native
	curl -fsSL -o $@.zip https://github.com/gfx-rs/wgpu-native/releases/download/v29.0.1.1/wgpu-linux-$(ARCH)-release.zip
	echo '$(WGPU_SHA256_$(ARCH))  $@.zip' | sha256sum -c -
	unzip -q -o -d $@.part $@.zip
	mv $@.part $@
build/tools/leanexe-wasmtime-host: hosts/wasmtime-host.c | $(WASMTIME)
	cc -std=c11 -Wall -Wextra -Werror -I$(WASMTIME)/include $< -L$(WASMTIME)/lib -lwasmtime \
	  -Wl,-rpath,'$$ORIGIN/wasmtime/$(notdir $(WASMTIME))/lib' -o $@
$(PERF)/validate: tests/performance/validate.c | $(WASMTIME)
	mkdir -p $(PERF)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I$(WASMTIME)/include $< -L$(WASMTIME)/lib -lwasmtime \
	  -Wl,-rpath,'$$ORIGIN/../tools/wasmtime/$(notdir $(WASMTIME))/lib' -o $@
$(PERF)/calls: tests/performance/numerical/calls.c tests/performance/wasm.h tests/performance/bench.h Makefile | $(WASMTIME)
	mkdir -p $(PERF)
	$(CC) -std=c11 -O3 -Wall -Wextra -Werror -I$(WASMTIME)/include $< -L$(WASMTIME)/lib -lwasmtime \
	  -Wl,-rpath,'$$ORIGIN/../tools/wasmtime/$(notdir $(WASMTIME))/lib' -o $@
build/fft/simd: tests/fft/simd.c tests/performance/wasm.h tests/performance/bench.h Makefile | $(WASMTIME)
	mkdir -p build/fft
	$(CC) -std=c11 -O3 -Wall -Wextra -Werror -I$(WASMTIME)/include $< -L$(WASMTIME)/lib -lwasmtime \
	  -Wl,-rpath,'$$ORIGIN/../tools/wasmtime/$(notdir $(WASMTIME))/lib' -o $@

# Optional, single-threaded native references for the paired FFT.  All downloads
# and compiled dependencies stay under build/fft/reference.
FFT_REF := build/fft/reference
FFTW := $(FFT_REF)/fftw-3.3.11
FFTW_SHA256 := 5630c24cdeb33b131612f7eb4b1a9934234754f9f388ff8617458d0be6f239a1
FFTW_FLAGS_aarch64 := --enable-neon --enable-armv8-cntvct-el0
FFTW_FLAGS_x86_64 := --enable-sse2 --enable-avx --enable-avx2

$(FFTW).tar.gz:
	mkdir -p $(FFT_REF)
	curl -fsSL -o $@.tmp https://www.fftw.org/$(notdir $@)
	echo '$(FFTW_SHA256)  $@.tmp' | sha256sum -c -
	mv $@.tmp $@

$(FFTW)/.measured-$(ARCH): $(FFTW).tar.gz
	echo '$(FFTW_SHA256)  $<' | sha256sum -c -
	tar -C $(FFT_REF) -xzf $<
	cd $(FFTW) && ./configure --disable-shared --enable-static $(FFTW_FLAGS_$(ARCH)) CC="$(CC)" CFLAGS="-O3 -march=native"
	cd $(FFTW) && $(CC) -O3 -march=native -dM -E -I. -Ikernel -Iapi kernel/timer.c >timer.macros
	grep -q '^#define HAVE_TICK_COUNTER[[:space:]]*$$' $(FFTW)/timer.macros
	$(MAKE) -C $(FFTW) -j$(WORKERS)
	$(MAKE) -C $(FFTW) check
	touch $@

$(FFT_REF)/fft-fftw: tests/fft/reference/fftw.c $(FFTW)/.measured-$(ARCH)
	$(CC) -std=c11 -O3 -march=native -Wall -Wextra -Werror -I$(FFTW)/api $< $(FFTW)/.libs/libfftw3.a -lm -o $@

.PHONY: fft-references fft-reference-bench
fft-references: $(FFT_REF)/fft-fftw
	CARGO_HOME=$(CURDIR)/$(FFT_REF)/cargo-home CARGO_TARGET_DIR=$(CURDIR)/$(FFT_REF)/target \
	  RUSTFLAGS="-Ctarget-cpu=native" cargo build --release --locked --manifest-path tests/fft/reference/Cargo.toml

fft-reference-bench: fft-references fft-simd-files fft-simd-inputs build/fft/simd $(PERF)/process $(OPT_HOST)
	uv run tests/fft/reference.py $(WASMTIME) --cc $(CC) $(if $(FFT_CPU),--cpu $(FFT_CPU))

build/tools/leanexe-webgpu-host: hosts/webgpu-host.c | $(WGPU)
	cc -std=c11 -Wall -Wextra -Werror -I$(WGPU)/include $< -L$(WGPU)/lib -lwgpu_native \
	  -Wl,-rpath,'$$ORIGIN/wgpu-native/$(notdir $(WGPU))/lib' -o $@
build/tools/leanexe-cuda-host: hosts/cuda-host.c
	mkdir -p build/tools
	cc -std=c11 -O2 -Wall -Wextra -Werror -I$${CUDA_HOME:-/usr/local/cuda}/include $< -lcuda -o $@

.PHONY: axioms-modules native-placements bessel-boundary float-words burgers-compare esp32-file-negative float-bits burgers-benchmark verification-record checked-imports replay replay-modules esp32-file-theorems runner-check build check axioms emit $(VERIFIED:%=emit-%) file-theorems $(FILES:%=file-%) case-lines \
  $(VERIFIED:%=case-lines-%) module-case-lines \
  cases $(VERIFIED:%=cases-%) accuracy $(ACCURACY:%=accuracy-%) uscale float64-check verified-checks drone gpt \
  module-cases chunks errorfree floatkeys linerating sgp4 regex polynomial linalginflated crown heat burgers ks trajectory positivity lineratingforecast fft spectral fourierlayer fno cells \
  jets forms relax linalginterval poisson poisson2 poissonnet poissonfno poissoncmp poissonlearned helmholtz conjunction talos script-host \
  slew-edges isla m7-isla $(ISLA:%=isla-%) \
  $(M7ISLA:%=m7-isla-%) \
  rv32-isla $(RV32ISLA:%=rv32-isla-%) running-sum running-sumfp pump-build pump wasi-process orderbook native-verified \
  $(VERIFIED:%=native-verified-%) native-aligned-verified \
  native-aligned native-run \
  native-bytes native-clight clight-rocq $(BAREMETAL:%=baremetal-%) bignum-calc-bare bignum-calc-image \
  baremetal-verified $(VERIFIED:%=baremetal-verified-%) m7-qemu m7-board $(M7:%=m7-qemu-%) $(M7BOARD:%=m7-board-%) rv32-qemu $(RV32Q:%=rv32-qemu-%) \
  wasi-checks wasi-bytes $(LINUX:%=linux-%) linux-a64-wasi-clocks $(WASI:%=wasi-%) wasi-host random-histogram \
  random-choice manifest-check bignum bignum-native wgsl ptx ptx-nearest gpt32-wasm gpt32-swiftshader gpt32-llvmpipe \
  gpt32-cuda layout doc-links vkb orbit attitude attitude-q gate-assignment gate-distribution gate passivesafety frames \
  elementary integration fouriercoeff fftbridge fourierfunctional linalgcontraction linalgaffine gausslegendre linalginflatedaffine linalginflatedmatmul linalginflatedmidrad linalginflatedmatmul-accumulation linalgtanhnet simpson integration-adaptive linalgchannel linalgchannel32 linalgchannel32host \
  conjunction-benchmark conjunction-cara conjunction-accuracy conjunction-sweep drone-oracle rcv-native rcv-maine-native \
  a64-encode m7-encode rv32-encode delim-mirror m7-image m7 req usart3 m7-cosim a64-cosim rv32-cosim rv32-gen rv32-windows rv32-bounds rv32-pump rv32-pumpwin a64-fpvectors a64-fpexhaust \
  rocq clightn references $(SHA3:%=sha3-vectors-%) m7-board-dwt m7-board-diag m7-board-cosim-image \
  m7-board-cosim-check m7-board-compare m7-board-replay esp32-images esp32-board \
  $(ESP32BOARD:%=esp32-board-%)

# Optional Linux register loops.  The x86-64 check uses the Rattle workspace.
REG_DIR := build/registers
REG_SRC := tests/performance/registers
REG_RS := --edition=2021 --crate-type=lib -C opt-level=3 -C panic=abort --emit=obj
REG_MODULES := LeanExe.Elf64 TestSupport.ArtifactAudit TestSupport.RegisterLoop.Source \
  TestSupport.RegisterLoop.Compiled TestSupport.RegisterLoop.Batch
REG_BUILD := lake -R -K leanThreads=1 build
REG_ENV := lake env tests/verified/checked-env.sh
ifeq ($(ARCH),x86_64)
REG_BUILD := lake -d x86 -R -K leanThreads=1 build
REG_ENV := lake -d x86 env tests/verified/checked-env.sh
REG_MODULES += DirectX86.RegisterLoop DirectX86.RegisterBaseline
REG_LINK := -Ix86 x86/native.c $(REG_DIR)/compiled.o
else ifeq ($(ARCH),aarch64)
REG_MODULES += TestSupport.RegisterLoop.A64 TestSupport.RegisterLoop.ArmCompiled
endif

.PHONY: perf-register-files perf-registers perf-registers-bench
$(REG_DIR)/rust.o: $(REG_SRC)/reference.rs
	mkdir -p $(REG_DIR)
	rustc $(REG_RS) $< -o $@

perf-register-files: $(REG_DIR)/rust.o
	mkdir -p $(REG_DIR)
ifeq ($(ARCH),x86_64)
	cmp lean-toolchain x86/lean-toolchain
	$(REG_BUILD) $(REG_MODULES) DirectX86.ObjectProgram DirectX86.PackedImage LeanExe.Pipeline.FileBytes
	$(REG_ENV) lean -j1 --run $(REG_SRC)/EmitX86.lean
	$(REG_ENV) lean -j1 --run tools/Emit.lean TestSupport.RegisterLoop.Compiled \
	  RegisterLoop.compiled.module $(REG_DIR)/compiled.wasm
	$(REG_ENV) lean -j1 --run x86/Compile.lean $(REG_DIR)/compiled.wasm $(REG_DIR)/compiled.o
else ifeq ($(ARCH),aarch64)
	$(REG_BUILD) $(REG_MODULES) LeanExe.Pipeline.FileBytes
	$(REG_ENV) lean -j1 --run $(REG_SRC)/EmitArm.lean
else
	$(error perf-registers requires x86-64 or AArch64)
endif
	$(REG_ENV) lean -j1 --run $(REG_SRC)/Inputs.lean >$(REG_DIR)/inputs.tmp
	mv $(REG_DIR)/inputs.tmp $(REG_DIR)/inputs.txt
	$(CC) $(PERF_CC) -c $(REG_SRC)/loop.S -o $(REG_DIR)/loop.o
	$(CC) $(PERF_CC) $(REG_SRC)/run.c $(REG_SRC)/reference.c $(REG_DIR)/loop.o \
	  $(REG_LINK) $(REG_DIR)/rust.o -o $(REG_DIR)/run

perf-registers: perf-register-files $(PERF)/process
	$(REG_ENV) uv run $(REG_SRC)/check.py $(REG_MODULES)

perf-registers-bench: perf-registers
	uv run $(REG_SRC)/bench.py --cc "$(CC)" --cflags "$(PERF_CC)" --rflags "$(REG_RS)" \
	  $(if $(BENCH_CORE),--cpu $(BENCH_CORE))

# Optional direct x86-64 Linux backend. Run the checked build in its own
# workspace so other targets do not need a checkout of Rattle.
X86_LEAN := lake -d x86 env tests/verified/checked-env.sh lean -j1
# A whole seven-instruction body using the ordinary stack lowering.
.PHONY: x86-det x86-det-proof
X86_DET := build/x86/det
x86-det:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Det DirectX86.Object LeanExe.Encoding
	mkdir -p $(X86_DET)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.Det LeanExe.X86.Det.source $(X86_DET)/det.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_DET)/det.wasm $(X86_DET)/det.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_DET)/det.o -o $(X86_DET)/det

x86-det-proof: x86-det
	lake -d x86 -R -K leanThreads=1 build DirectX86.DetBody DirectX86.ImageProof DirectX86.CompiledFrame LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/DetFile.olean x86/DirectX86/DetFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.DetFile
	test "$$($(X86_DET)/det det 5 2 3 4)" = 14
	test "$$($(X86_DET)/det det 1 2 3 4)" = 18446744073709551614

# A real out-of-line call with a live operand below four arguments.
.PHONY: x86-det-plus x86-det-plus-object x86-det-plus-proof
X86_PLUS := build/x86/det-plus
x86-det-plus:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.DetPlus DirectX86.Object LeanExe.Encoding
	mkdir -p $(X86_PLUS)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.DetPlus LeanExe.X86.DetPlus.source $(X86_PLUS)/plus.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_PLUS)/plus.wasm $(X86_PLUS)/plus.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_PLUS)/plus.o -o $(X86_PLUS)/plus

x86-det-plus-object: x86-det-plus
	lake -d x86 -R -K leanThreads=1 build DirectX86.DetBody DirectX86.DetPlusInvoke DirectX86.CompiledFrame \
	  DirectX86.ImageProof DirectX86.CompileStages DirectX86.CompiledCall LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/DetPlusObject.olean x86/DirectX86/DetPlusObject.lean

x86-det-plus-proof: x86-det-plus-object
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlCompiler
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/DetPlusChecked.olean x86/DirectX86/DetPlusChecked.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/DetPlusFile.olean x86/DirectX86/DetPlusFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.DetPlusObject DirectX86.DetPlusChecked DirectX86.DetPlusFile
	$(X86_LEAN) --run x86/Checked.lean $(X86_PLUS)/plus.wasm $(X86_PLUS)/checked.o
	cmp $(X86_PLUS)/plus.o $(X86_PLUS)/checked.o
	test "$$($(X86_PLUS)/plus detPlusOne 5 2 3 4)" = 15
	test "$$($(X86_PLUS)/plus detPlusOne 1 2 3 4)" = 18446744073709551615
	$(X86_CC) x86/native.c x86/nested.c $(X86_PLUS)/plus.o -o $(X86_PLUS)/budgets
	$(X86_PLUS)/budgets

# A complete general compiler equality over a small module, followed by
# linked body location and all-input register semantics.
.PHONY: x86-madd x86-madd-proof
X86_MADD := build/x86/madd
x86-madd:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Madd DirectX86.Object LeanExe.Encoding
	mkdir -p $(X86_MADD)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.Madd LeanExe.X86.Madd.source $(X86_MADD)/madd.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_MADD)/madd.wasm $(X86_MADD)/madd.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_MADD)/madd.o -o $(X86_MADD)/madd

x86-madd-proof: x86-madd
	lake -d x86 -R -K leanThreads=1 build DirectX86.SelectedProof DirectX86.CompiledRegister LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/MaddFile.olean x86/DirectX86/MaddFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.MaddFile
	test "$$($(X86_MADD)/madd madd 6 7 5)" = 47
	test "$$($(X86_MADD)/madd madd 18446744073709551615 2 3)" = 1
	status=0; $(X86_MADD)/madd madd 6 7 5 >/dev/full || status=$$?; test $$status = 7

.PHONY: x86-lower x86-rattle x86-poly
x86-lower:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Check

X86_AUDIT := DirectX86 DirectX86.Check DirectX86.BranchCheck DirectX86.InlineCheck \
  DirectX86.RuntimeCheck DirectX86.AssemblerCheck DirectX86.ScalarCheck DirectX86.NativeCheck

x86-rattle:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build $(X86_AUDIT)
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only $(X86_AUDIT)

# Requires Linux on x86-64 with permission to execute files in build/x86.
# Always re-elaborate the file theorem, even when only the ELF changed.
x86-poly:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86 DirectX86.Check DirectX86.NativeCheck \
	  DirectX86.PolyProof Verified.Examples.WordCases LeanExe.Encoding LeanExe.Pipeline.FileBytes
	$(X86_LEAN) --run x86/Run.lean build/x86
	$(X86_LEAN) --run x86/Emit.lean build/x86/poly.wasm poly build/x86/decoded.elf 0 0 0
	cmp build/x86/poly.elf build/x86/decoded.elf
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/PolyFile.olean x86/DirectX86/PolyFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86 DirectX86.PolyFile

# Check straight-line calls and nested comparisons.
.PHONY: x86-choices x86-examples
x86-choices:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Square DirectX86.SumSq DirectX86.Clamp \
	  DirectX86.InlineCheck DirectX86.BranchCheck DirectX86.NativeCheck Verified.Examples.WordCases LeanExe.Encoding LeanExe.Pipeline.FileBytes
	$(X86_LEAN) --run x86/Examples.lean build/x86
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ChoiceFiles.olean x86/DirectX86/ChoiceFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.ChoiceFiles

x86-examples: x86-poly
	$(MAKE) x86-choices

# Reuse the same machine code across every input in each export's corpus.
.PHONY: x86-functions
x86-functions:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.RuntimeExamples DirectX86.RuntimeCheck DirectX86.LinkProof LeanExe.Encoding LeanExe.Pipeline.FileBytes \
	  Verified.Examples.Poly Verified.Examples.Calls Verified.Examples.Select Verified.Examples.WordCases
	$(X86_LEAN) --run x86/RuntimeCases.lean build/x86
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror x86/functions.c x86/functions.S -o build/x86/functions
	build/x86/functions < build/x86/functions.txt
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/FunctionFiles.olean x86/DirectX86/FunctionFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.FunctionFiles

# Compile one complete LeanExe Wasm module into a System V ELF64 object.
.PHONY: x86-object x86-compile x86-invoke
X86_CC = $(CC) -std=c11 -O2 -Wall -Wextra -Werror
X86_OUT ?= build/x86/module
x86-object:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Artifact DirectX86.AssemblerCheck DirectX86.ScalarCheck

x86-compile: x86-object
	test -n "$(WASM)"
	mkdir -p "$(dir $(X86_OUT))"
	$(X86_LEAN) --run x86/Compile.lean "$(WASM)" "$(X86_OUT).o"

x86-invoke: x86-compile
	$(X86_CC) x86/native.c x86/invoke.c "$(X86_OUT).o" -o "$(X86_OUT)"

# One call to a certified word transition per input line.
.PHONY: x86-word-sum x86-word-sum-proof
X86_WORD_SUM := build/x86/word-sum
x86-word-sum:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.WordSum DirectX86.Execution LeanExe.Encoding
	mkdir -p $(X86_WORD_SUM)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.WordSum LeanExe.X86.WordSum.source $(X86_WORD_SUM)/step.wasm
	$(X86_LEAN) --run x86/Pure.lean $(X86_WORD_SUM)/step.wasm $(X86_WORD_SUM)/step.o
	$(X86_CC) x86/native.c x86/word-sum.c $(X86_WORD_SUM)/step.o -o $(X86_WORD_SUM)/sum

x86-word-sum-proof: x86-word-sum
	lake -d x86 -R -K leanThreads=1 build DirectX86.WordStream DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/WordSumObject.olean x86/DirectX86/WordSumObject.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/WordSumFile.olean x86/DirectX86/WordSumFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.WordSumFile
	node x86/word-sum.mjs $(X86_WORD_SUM)/sum

# Use the ordinary stack compiler with a mutable accumulator.
.PHONY: x86-mutable-sum x86-mutable-sum-proof
X86_MUTABLE_SUM := build/x86/mutable-sum
x86-mutable-sum:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.MutableSum DirectX86.FlowCall LeanExe.Encoding
	mkdir -p $(X86_MUTABLE_SUM)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.MutableSum LeanExe.X86.MutableSum.source $(X86_MUTABLE_SUM)/step.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_MUTABLE_SUM)/step.wasm $(X86_MUTABLE_SUM)/step.o
	$(X86_CC) x86/native.c x86/word-sum.c $(X86_MUTABLE_SUM)/step.o -o $(X86_MUTABLE_SUM)/sum

x86-mutable-sum-proof: x86-mutable-sum
	lake -d x86 -R -K leanThreads=1 build DirectX86.MutableFlow DirectX86.VerifiedProof DirectX86.WordStream DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/MutableSumObject.olean x86/DirectX86/MutableSumObject.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/MutableSumFile.olean x86/DirectX86/MutableSumFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.MutableSumFile
	$(X86_LEAN) --run x86/Verified.lean $(X86_MUTABLE_SUM)/step.wasm $(X86_MUTABLE_SUM)/verified.o
	cmp $(X86_MUTABLE_SUM)/step.o $(X86_MUTABLE_SUM)/verified.o
	node x86/word-sum.mjs $(X86_MUTABLE_SUM)/sum

# Two real calls share the same lower stack space.
.PHONY: x86-double-det x86-double-det-object x86-double-det-proof
X86_DOUBLE := build/x86/double-det
x86-double-det:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.DoubleDet DirectX86.ControlCompiler LeanExe.Encoding
	mkdir -p $(X86_DOUBLE)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.DoubleDet LeanExe.X86.DoubleDet.source $(X86_DOUBLE)/double.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_DOUBLE)/double.wasm $(X86_DOUBLE)/double.o
	$(X86_LEAN) --run x86/Checked.lean $(X86_DOUBLE)/double.wasm $(X86_DOUBLE)/checked.o
	cmp $(X86_DOUBLE)/double.o $(X86_DOUBLE)/checked.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_DOUBLE)/double.o -o $(X86_DOUBLE)/double

x86-double-det-object: x86-double-det
	lake -d x86 -R -K leanThreads=1 build DirectX86.ScanSlices DirectX86.ImageProof DirectX86.CompileStages DirectX86.CompiledCall LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/DoubleDetObject.olean x86/DirectX86/DoubleDetObject.lean

x86-double-det-proof: x86-double-det-object
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlCompiler
	$(OBJCOPY) -O binary -j .text $(X86_DOUBLE)/double.o $(X86_DOUBLE)/text.bin
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/DoubleDetFile.olean x86/DirectX86/DoubleDetFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.DoubleDetFile
	test "$$($(X86_DOUBLE)/double doubleDet 5 2 3 4)" = 29
	test "$$($(X86_DOUBLE)/double doubleDet 1 2 3 4)" = 18446744073709551613

# Prove nested source calls and an unrolled loop through a linked export.
.PHONY: x86-score x86-score-scan x86-score-links x86-score-image x86-score-proof
X86_SCORE := build/x86/score
x86-score:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Score DirectX86.Object LeanExe.Encoding
	mkdir -p $(X86_SCORE)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.Score LeanExe.X86.Score.source $(X86_SCORE)/score.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_SCORE)/score.wasm $(X86_SCORE)/score.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_SCORE)/score.o -o $(X86_SCORE)/score

x86-score-scan: x86-score
	lake -d x86 -R -K leanThreads=1 build DirectX86.ScanParts DirectX86.CompileStages DirectX86.ExportRule DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScoreBase.olean x86/DirectX86/ScoreBase.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScoreDraft.olean x86/DirectX86/ScoreDraft.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScoreScan.olean x86/DirectX86/ScoreScan.lean

x86-score-links: x86-score-scan
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScoreLinks.olean x86/DirectX86/ScoreLinks.lean

x86-score-image: x86-score-links
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScoreImage.olean x86/DirectX86/ScoreImage.lean

x86-score-proof: x86-score-image
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScoreFile.olean x86/DirectX86/ScoreFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.ScoreFile
	$(X86_LEAN) --run x86/Verified.lean $(X86_SCORE)/score.wasm $(X86_SCORE)/verified.o
	cmp $(X86_SCORE)/score.o $(X86_SCORE)/verified.o
	test "$$($(X86_SCORE)/score score 3 8)" = 18
	test "$$($(X86_SCORE)/score score 8 3)" = 18
	test "$$($(X86_SCORE)/score score 0 18446744073709551615)" = 0

# Exercise the ordinary stack compiler and an input-dependent back edge.
.PHONY: x86-mul-loop x86-mul-loop-proof
X86_MUL_LOOP := build/x86/mul-loop
x86-mul-loop:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.MulLoop LeanExe.Encoding
	mkdir -p $(X86_MUL_LOOP)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.MulLoop LeanExe.X86.MulLoop.source $(X86_MUL_LOOP)/mul.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_MUL_LOOP)/mul.wasm $(X86_MUL_LOOP)/mul.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_MUL_LOOP)/mul.o -o $(X86_MUL_LOOP)/mul

x86-mul-loop-proof: x86-mul-loop
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlCompiler DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/MulLoopFile.olean x86/DirectX86/MulLoopFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.MulLoopFile
	$(X86_LEAN) --run x86/Checked.lean $(X86_MUL_LOOP)/mul.wasm $(X86_MUL_LOOP)/checked.o
	cmp $(X86_MUL_LOOP)/mul.o $(X86_MUL_LOOP)/checked.o
	test "$$($(X86_MUL_LOOP)/mul mulLoop 0 2 7)" = 7
	test "$$($(X86_MUL_LOOP)/mul mulLoop 1000000 7 9)" = 7000009
	test "$$($(X86_MUL_LOOP)/mul mulLoop 3 18446744073709551615 4)" = 1

.PHONY: x86-mixed-sum x86-mixed-sum-proof
X86_MIXED_SUM := build/x86/mixed-sum
x86-mixed-sum:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.MixedSum DirectX86.ControlCompiler LeanExe.Encoding
	mkdir -p $(X86_MIXED_SUM)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.MixedSum LeanExe.X86.MixedSum.source $(X86_MIXED_SUM)/step.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_MIXED_SUM)/step.wasm $(X86_MIXED_SUM)/step.o
	$(X86_LEAN) --run x86/Checked.lean $(X86_MIXED_SUM)/step.wasm $(X86_MIXED_SUM)/checked.o
	cmp $(X86_MIXED_SUM)/step.o $(X86_MIXED_SUM)/checked.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_MIXED_SUM)/step.o -o $(X86_MIXED_SUM)/sum
	test "$$($(X86_MIXED_SUM)/sum sum32 4294967295 1)" = 0
	test "$$($(X86_MIXED_SUM)/sum sum32 18446744073709551615 18446744073709551615)" = 4294967294
	test "$$($(X86_MIXED_SUM)/sum sum32 4294967296 18446744069414584362)" = 42
	test "$$($(X86_MIXED_SUM)/sum sum32 9 10)" = 19

x86-mixed-sum-proof: x86-mixed-sum
	lake -d x86 -R -K leanThreads=1 build DirectX86.TypedArtifact DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/MixedSumFile.olean x86/DirectX86/MixedSumFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.MixedSumFile

.PHONY: x86-max-plus x86-max-plus-proof
X86_MAX_PLUS := build/x86/max-plus
x86-max-plus:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.MaxPlus DirectX86.ControlCompiler LeanExe.Encoding
	mkdir -p $(X86_MAX_PLUS)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.MaxPlus LeanExe.X86.MaxPlus.source $(X86_MAX_PLUS)/step.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_MAX_PLUS)/step.wasm $(X86_MAX_PLUS)/step.o
	$(X86_LEAN) --run x86/Checked.lean $(X86_MAX_PLUS)/step.wasm $(X86_MAX_PLUS)/checked.o
	cmp $(X86_MAX_PLUS)/step.o $(X86_MAX_PLUS)/checked.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_MAX_PLUS)/step.o -o $(X86_MAX_PLUS)/sum
	test "$$($(X86_MAX_PLUS)/sum maxPlus 1 7 2)" = 8
	test "$$($(X86_MAX_PLUS)/sum maxPlus 3 2 9)" = 12
	test "$$($(X86_MAX_PLUS)/sum maxPlus 3 5 5)" = 8
	test "$$($(X86_MAX_PLUS)/sum maxPlus 1 4294967295 12)" = 0
	test "$$($(X86_MAX_PLUS)/sum maxPlus 18446744073709551615 4294967296 1)" = 0

x86-max-plus-proof: x86-max-plus
	lake -d x86 -R -K leanThreads=1 build DirectX86.TypedArtifact DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/MaxPlusFile.olean x86/DirectX86/MaxPlusFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.MaxPlusFile

.PHONY: x86-loop-call x86-loop-call-object x86-loop-call-proof
X86_LOOP_CALL := build/x86/loop-call
x86-loop-call:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.LoopCall DirectX86.ControlCompiler LeanExe.Encoding
	mkdir -p $(X86_LOOP_CALL)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.LoopCall LeanExe.X86.LoopCall.source $(X86_LOOP_CALL)/loop.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_LOOP_CALL)/loop.wasm $(X86_LOOP_CALL)/loop.o
	$(X86_LEAN) --run x86/Checked.lean $(X86_LOOP_CALL)/loop.wasm $(X86_LOOP_CALL)/checked.o
	cmp $(X86_LOOP_CALL)/loop.o $(X86_LOOP_CALL)/checked.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_LOOP_CALL)/loop.o -o $(X86_LOOP_CALL)/loop
	test "$$($(X86_LOOP_CALL)/loop loopCall 0 2 7)" = 7
	test "$$($(X86_LOOP_CALL)/loop loopCall 1000000 7 9)" = 7000009
	test "$$($(X86_LOOP_CALL)/loop loopCall 3 18446744073709551615 4)" = 1

x86-loop-call-object: x86-loop-call
	lake -d x86 -R -K leanThreads=1 build DirectX86.ScanSlices DirectX86.ImageProof DirectX86.CompileStages DirectX86.CompiledCall LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/LoopCallObject.olean x86/DirectX86/LoopCallObject.lean

x86-loop-call-proof: x86-loop-call-object
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlSimulation
	$(OBJCOPY) -O binary -j .text $(X86_LOOP_CALL)/loop.o $(X86_LOOP_CALL)/text.bin
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/LoopCallRoute.olean x86/DirectX86/LoopCallRoute.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/LoopCallFile.olean x86/DirectX86/LoopCallFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.LoopCallFile

.PHONY: x86-weighted-sum x86-weighted-sum-proof
x86-weighted-sum: x86-loop-call
	$(X86_CC) x86/native.c x86/weighted-sum.c $(X86_LOOP_CALL)/loop.o -o $(X86_LOOP_CALL)/weighted
	node x86/word-sum.mjs $(X86_LOOP_CALL)/weighted --weighted

x86-weighted-sum-proof: x86-loop-call-proof x86-weighted-sum
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlStream
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/WeightedFile.olean x86/DirectX86/WeightedFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.WeightedFile

.PHONY: x86-reset-sum x86-reset-sum-proof
X86_RESET_SUM := build/x86/reset-sum
x86-reset-sum:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.ResetSum DirectX86.ControlCompiler LeanExe.Encoding
	mkdir -p $(X86_RESET_SUM)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.ResetSum LeanExe.X86.ResetSum.source $(X86_RESET_SUM)/step.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_RESET_SUM)/step.wasm $(X86_RESET_SUM)/step.o
	$(X86_LEAN) --run x86/Checked.lean $(X86_RESET_SUM)/step.wasm $(X86_RESET_SUM)/checked.o
	cmp $(X86_RESET_SUM)/step.o $(X86_RESET_SUM)/checked.o
	$(X86_CC) x86/native.c x86/reset-sum.c $(X86_RESET_SUM)/step.o -o $(X86_RESET_SUM)/reset
	node x86/word-sum.mjs $(X86_RESET_SUM)/reset --reset

x86-reset-sum-proof: x86-reset-sum
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlStream DirectX86.ScanSlices DirectX86.ImageProof DirectX86.CompileStages DirectX86.CompiledCall LeanExe.Pipeline.FileBytes
	$(OBJCOPY) -O binary -j .text $(X86_RESET_SUM)/step.o $(X86_RESET_SUM)/text.bin
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ResetSumObject.olean x86/DirectX86/ResetSumObject.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ResetSumFile.olean x86/DirectX86/ResetSumFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.ResetSumFile

.PHONY: x86-rec-add x86-rec-add-object x86-rec-add-proof
X86_REC_ADD := build/x86/rec-add
x86-rec-add:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.RecAdd DirectX86.ControlCompiler LeanExe.Encoding
	mkdir -p $(X86_REC_ADD)
	$(X86_LEAN) --run tools/Emit.lean DirectX86.RecAdd LeanExe.X86.RecAdd.source $(X86_REC_ADD)/rec.wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_REC_ADD)/rec.wasm $(X86_REC_ADD)/rec.o
	$(X86_LEAN) --run x86/Checked.lean $(X86_REC_ADD)/rec.wasm $(X86_REC_ADD)/checked.o
	cmp $(X86_REC_ADD)/rec.o $(X86_REC_ADD)/checked.o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_REC_ADD)/rec.o -o $(X86_REC_ADD)/rec
	test "$$($(X86_REC_ADD)/rec recAdd 0 2 7)" = 7
	test "$$($(X86_REC_ADD)/rec recAdd 100 7 9)" = 709
	test "$$($(X86_REC_ADD)/rec recAdd 3 18446744073709551615 4)" = 1

x86-rec-add-object: x86-rec-add
	lake -d x86 -R -K leanThreads=1 build DirectX86.ScanSlices DirectX86.ImageProof DirectX86.CompileStages DirectX86.CompiledCall LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/RecAddObject.olean x86/DirectX86/RecAddObject.lean

x86-rec-add-proof: x86-rec-add-object
	$(OBJCOPY) -O binary -j .text $(X86_REC_ADD)/rec.o $(X86_REC_ADD)/text.bin
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlSimulation DirectX86.RecAddProof DirectX86.RecAddValidity DirectX86.LinkedBodies DirectX86.ImageProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/RecAddFile.olean x86/DirectX86/RecAddFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.RecAddFile

# Validate native control and call windows and reject damaged displacements.
.PHONY: x86-checked-cases
x86-checked-cases:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlCompiler DirectX86.Outward DirectX86.DoubleDet DirectX86.LoopCall DirectX86.RecAdd LeanExe.Encoding
	$(X86_LEAN) --run x86/CheckedCases.lean

# Require execution on every terminating word invocation, including native loops.
.PHONY: x86-compile-checked
x86-compile-checked:
	test -n "$(WASM)"
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.ControlCompiler
	mkdir -p "$(dir $(X86_OUT))"
	$(X86_LEAN) --run x86/Checked.lean "$(WASM)" "$(X86_OUT).o"

# Require execution proofs for all definitions, including mutable word programs.
.PHONY: x86-compile-verified
x86-compile-verified:
	test -n "$(WASM)"
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.ObjectCalls
	mkdir -p "$(dir $(X86_OUT))"
	$(X86_LEAN) --run x86/Verified.lean "$(WASM)" "$(X86_OUT).o"

# Accept only import-free modules with a complete generic call proof per function.
.PHONY: x86-compile-pure x86-pure-check
x86-compile-pure:
	test -n "$(WASM)"
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Backend
	mkdir -p "$(dir $(X86_OUT))"
	$(X86_LEAN) --run x86/Pure.lean "$(WASM)" "$(X86_OUT).o"

x86-pure-check: x86-det-proof x86-madd-proof x86-det-plus-proof
	lake -d x86 -R -K leanThreads=1 build DirectX86.Backend
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/PureFiles.olean x86/DirectX86/PureFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.PureFiles
	$(X86_LEAN) --run x86/Pure.lean $(X86_DET)/det.wasm $(X86_DET)/pure.o
	cmp $(X86_DET)/det.o $(X86_DET)/pure.o
	$(X86_LEAN) --run x86/Pure.lean $(X86_MADD)/madd.wasm $(X86_MADD)/pure.o
	cmp $(X86_MADD)/madd.o $(X86_MADD)/pure.o

.PHONY: x86-installed-proofs
x86-installed-proofs: x86-pure-check
	lake -d x86 -R -K leanThreads=1 build DirectX86.ExecutionWindow
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/InstalledFiles.olean x86/DirectX86/InstalledFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.InstalledFiles

.PHONY: x86-gcd x86-gcd-proof
X86_GCD := build/x86/gcd/gcd
x86-gcd:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object LeanExe.Encoding Library.Numerics.Arithmetic.Gcd.Compiled
	mkdir -p $(dir $(X86_GCD))
	$(X86_LEAN) --run tools/Emit.lean Library.Numerics.Arithmetic.Gcd.Compiled \
	  Library.Numerics.Arithmetic.Gcd.compiled.module $(X86_GCD).wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_GCD).wasm $(X86_GCD).o
	$(X86_CC) x86/native.c x86/invoke.c $(X86_GCD).o -o $(X86_GCD)

x86-gcd-proof: x86-gcd
	lake -d x86 -R -K leanThreads=1 build DirectX86.GcdModule DirectX86.ObjectProgram DirectX86.PackedImage LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/GcdFile.olean x86/DirectX86/GcdFile.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.GcdFile
	result=$$($(X86_GCD) gcd 18446744073709551615 12297829382473034410) && test "$$result" = 6148914691236517205

.PHONY: x86-verified-check
x86-verified-check: x86-pure-check x86-mutable-sum-proof x86-gcd-proof
	lake -d x86 -R -K leanThreads=1 build DirectX86.LinearPass DirectX86.VerifiedCoverage DirectX86.ExportRule DirectX86.ObjectCalls
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/VerifiedFiles.olean x86/DirectX86/VerifiedFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.VerifiedFiles
	$(X86_LEAN) --run x86/VerifiedCases.lean
	$(X86_LEAN) --run x86/Verified.lean $(X86_DET)/det.wasm $(X86_DET)/verified.o
	cmp $(X86_DET)/det.o $(X86_DET)/verified.o
	$(X86_LEAN) --run x86/Verified.lean $(X86_MADD)/madd.wasm $(X86_MADD)/verified.o
	cmp $(X86_MADD)/madd.o $(X86_MADD)/verified.o

.PHONY: x86-scalars
x86-scalars:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object DirectX86.ScalarCheck LeanExe.Encoding Interpreter.Wasm.Semantics
	$(X86_LEAN) --run x86/ScalarCases.lean build/x86
	$(X86_CC) x86/native.c x86/scalar.c build/x86/scalar.o -o build/x86/scalar
	build/x86/scalar < build/x86/scalar.txt
	node x86/scalar-differential.mjs build/x86

.PHONY: x86-state
x86-state:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object DirectX86.StateModule
	$(X86_LEAN) --run x86/StateCases.lean build/x86
	$(X86_CC) x86/native.c x86/state.c build/x86/state.o -o build/x86/state
	build/x86/state

.PHONY: x86-state-proof
x86-state-proof: x86-state
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.ImageProof DirectX86.PackedImage \
		DirectX86.LinkedImage DirectX86.StateRepeat DirectX86.StateSimulation LeanExe.Pipeline.FileBytes \
		DirectX86.StateValidity DirectX86.StateReentry DirectX86.InfoResult
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/StateObject.olean x86/DirectX86/StateObject.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/StateImage.olean x86/DirectX86/StateImage.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/StateRun.olean x86/DirectX86/StateRun.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/StateExports.olean x86/DirectX86/StateExports.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.StateRun DirectX86.StateExports

.PHONY: x86-modules
X86_GENERAL := build/x86/general
x86-modules:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object LeanExe.Encoding Verified.Examples.WordCases \
	  $(addprefix Verified.Examples.,Poly Calls Select Mix Lets Loops Arrays Floats Floats32)
	$(X86_LEAN) --run x86/ModuleCases.lean $(X86_GENERAL)
	set -e; for module in poly calls select mix lets loops floats floats32; do \
	  file="$(X86_GENERAL)/$$module"; \
	  $(X86_CC) x86/native.c x86/modules.c "$$file.o" -o "$$file"; \
	  "$$file" < "$$file.txt"; \
	done
	$(X86_CC) x86/native.c x86/arrays.c $(X86_GENERAL)/arrays.o -o $(X86_GENERAL)/arrays
	$(X86_GENERAL)/arrays
	node x86/differential.mjs $(X86_GENERAL)

.PHONY: x86-module-proofs
x86-module-proofs: x86-modules
	lake -d x86 -R -K leanThreads=1 build DirectX86.RuntimeExamples DirectX86.ObjectFile DirectX86.SelectedProof LeanExe.Pipeline.FileBytes
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ModuleFiles.olean x86/DirectX86/ModuleFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.ModuleFiles

.PHONY: x86-wasi
x86-wasi: x86-compile
	$(X86_CC) x86/native.c x86/wasi.c "$(X86_OUT).o" -o "$(X86_OUT)"

# Emit the existing demos, then use the same compiler entry point as x86-wasi.
X86_COMMANDS := build/x86/commands
X86_PROGRAM = $(X86_COMMANDS)/$(patsubst x86-%,%,$@)
.PHONY: x86-sum x86-sumfp x86-copy x86-commands x86-commands-check
x86-sum: X86_SOURCE := Demos.RunningSum.Module
x86-sum: X86_VALUE := Demos.RunningSum.module
x86-sumfp: X86_SOURCE := Demos.RunningSumFp.Module
x86-sumfp: X86_VALUE := Demos.RunningSumFp.module
x86-copy: X86_SOURCE := Verified.Examples.WasiReadAll
x86-copy: X86_VALUE := Verified.Examples.WasiReadAll.command.module
x86-sum x86-sumfp x86-copy:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object LeanExe.Encoding $(X86_SOURCE)
	mkdir -p $(X86_COMMANDS)
	$(X86_LEAN) --run tools/Emit.lean $(X86_SOURCE) $(X86_VALUE) $(X86_PROGRAM).wasm
	$(X86_LEAN) --run x86/Compile.lean $(X86_PROGRAM).wasm $(X86_PROGRAM).o
	$(X86_CC) x86/native.c x86/wasi.c $(X86_PROGRAM).o -o $(X86_PROGRAM)

.PHONY: x86-sum-static
x86-sum-static: x86-sum
	$(X86_CC) -Os -fno-if-conversion -fno-if-conversion2 -ffreestanding \
	  -fno-pie -no-pie -static -nostdlib \
	  -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
	  -Wl,--build-id=none,-z,noexecstack x86/sum-static.c \
	  $(X86_COMMANDS)/sum.o -o $(X86_COMMANDS)/sum-static

x86-commands:
	$(MAKE) x86-sum-static x86-sumfp x86-copy -j1

# These modules read the artifact files at elaboration, so always recheck.
.PHONY: x86-sum-proof x86-copy-proof x86-sumfp-proof x86-command-proofs
X86_SUM_DEPS := DirectX86.StaticRun DirectX86.StaticErrors DirectX86.StaticBounds DirectX86.FairRun DirectX86.StaticLaunch Demos.RunningSum.Correct
X86_SUM_FILES := SumObject SumImage SumFile StaticFile StaticLoader StaticProgram
X86_FP_FILES := SumFpObject SumFpImage SumFpFile
X86_COPY_FILES := CopyImage CopyFile

x86-sum-proof: x86-sum-static
x86-sum-proof: X86_PROOF_DEPS := $(X86_SUM_DEPS)
x86-sum-proof: X86_FILE_PROOFS := $(X86_SUM_FILES)
x86-copy-proof: x86-copy
x86-copy-proof: X86_PROOF_DEPS := Verified.Examples.WasiReadAllSteady
x86-copy-proof: X86_FILE_PROOFS := $(X86_COPY_FILES)
x86-sumfp-proof: x86-sumfp
x86-sumfp-proof: X86_PROOF_DEPS := Demos.RunningSumFp.Correct
x86-sumfp-proof: X86_FILE_PROOFS := $(X86_FP_FILES)
x86-command-proofs: x86-commands
x86-command-proofs: X86_PROOF_DEPS := $(X86_SUM_DEPS) Demos.RunningSumFp.Correct Verified.Examples.WasiReadAllSteady
x86-command-proofs: X86_FILE_PROOFS := $(X86_SUM_FILES) $(X86_FP_FILES) $(X86_COPY_FILES)
x86-sum-proof x86-copy-proof x86-sumfp-proof x86-command-proofs:
	lake -d x86 -R -K leanThreads=1 build DirectX86.CommandStart DirectX86.PackedImage DirectX86.ImportProof LeanExe.Pipeline.FileBytes $(X86_PROOF_DEPS)
	set -e; for mod in $(X86_FILE_PROOFS); do \
	  $(X86_LEAN) -R x86 -o "x86/.lake/build/lib/lean/DirectX86/$$mod.olean" "x86/DirectX86/$$mod.lean"; \
	done
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only $(addprefix DirectX86.,$(X86_FILE_PROOFS))

x86-commands-check: x86-command-proofs
	$(X86_LEAN) --run tests/running-sum/Cases.lean $(X86_COMMANDS)/sum-cases
	$(X86_LEAN) --run tests/running-sumfp/Cases.lean $(X86_COMMANDS)/sumfp-cases
	set -e; for name in sum sumfp copy; do \
	  file="$(X86_COMMANDS)/$$name"; \
	  $(X86_CC) x86/native.c x86/wasi.c x86/short-io.c "$$file.o" \
	    -Wl,--wrap=readv,--wrap=writev -o "$$file-short"; \
	done
	node x86/commands.mjs $(X86_COMMANDS)

.PHONY: x86-wasi-check
X86_WASI := build/x86/wasi
x86-wasi-check:
	cmp lean-toolchain x86/lean-toolchain
	lake -d x86 -R -K leanThreads=1 build DirectX86.Object LeanExe.Encoding \
	  $(addprefix Verified.Examples.Wasi,ReadAll ClockRandom Files Prestat Sys SysEnviron)
	$(X86_LEAN) --run x86/WasiCases.lean $(X86_WASI)
	$(X86_CC) -c x86/native.c -o $(X86_WASI)/native.o
	$(X86_CC) -c x86/wasi.c -o $(X86_WASI)/host.o
	set -e; for module in readall clockrandom files prestat args environ fault signature stat \
	  close twice escape invalid utf8 sync badflags; do \
	  file="$(X86_WASI)/$$module"; \
	  $(X86_CC) $(X86_WASI)/native.o $(X86_WASI)/host.o "$$file.o" -o "$$file"; \
	done
	node x86/wasi.mjs $(X86_WASI)

# The scanner supplies candidates. Check each one independently in Lean.
.PHONY: x86-slot-proofs
x86-slot-proofs: x86-commands
	lake -d x86 -R -K leanThreads=1 build DirectX86.SlotPairFile
	node x86/slots.mjs $(X86_COMMANDS)
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/SlotFiles.olean x86/DirectX86/SlotFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.SlotFiles

# The candidate list does not supply any of the executable bytes.
.PHONY: x86-window-proofs
x86-window-proofs: x86-commands
	lake -d x86 -R -K leanThreads=1 build DirectX86.LinkedWindow
	node x86/calls.mjs $(X86_COMMANDS) sum sumfp copy
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/WindowFiles.olean x86/DirectX86/WindowFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.WindowFiles

# Compose source decoding, stack arithmetic and the linked operand loads.
.PHONY: x86-record-proofs
x86-record-proofs: x86-slot-proofs x86-command-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.RecordSegment
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/RecordFiles.olean x86/DirectX86/RecordFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.RecordFiles

# Follow the release loop through narrowing, mutable locals and its increment.
.PHONY: x86-local-proofs
x86-local-proofs: x86-record-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.RecordAddress
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/LocalFiles.olean x86/DirectX86/LocalFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.LocalFiles

# Check the linear memory access between the two adjacent segments.
.PHONY: x86-load-proofs
x86-load-proofs: x86-local-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.LoopCertificate
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/LoadFiles.olean x86/DirectX86/LoadFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.LoadFiles

# Discharge the loop body for scalar fields in each of the three executables.
.PHONY: x86-scalar-loop-proofs
x86-scalar-loop-proofs: x86-load-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.ScalarCertificate
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/ScalarFiles.olean x86/DirectX86/ScalarFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.ScalarFiles

# Recompile the full loop with its external targets in the linked files.
.PHONY: x86-loop-compiler-proofs
x86-loop-compiler-proofs: x86-scalar-loop-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.LoopCompile
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/LoopFiles.olean x86/DirectX86/LoopFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.LoopFiles

# Compose the two body paths for any mask with null child pointers.
.PHONY: x86-null-loop-proofs
x86-null-loop-proofs: x86-loop-compiler-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.NullCertificate
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/NullFiles.olean x86/DirectX86/NullFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.NullFiles

# Connect the guarded heap update to the release helper.
.PHONY: x86-store-proofs
x86-store-proofs: x86-null-loop-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.StoreCertificate
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/StoreFiles.olean x86/DirectX86/StoreFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.StoreFiles

# Execute the recompiled scan, including live-child heap writes.
.PHONY: x86-ref-proofs
x86-ref-proofs: x86-store-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.RefCertificate
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/RefFiles.olean x86/DirectX86/RefFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.RefFiles

# Tie the initialized scan to an arbitrary continuation.
.PHONY: x86-counted-proofs
x86-counted-proofs: x86-ref-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.StageCounted
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/CountedFiles.olean x86/DirectX86/CountedFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.CountedFiles

# Read the file theorem modules only after refreshing their artifacts.
.PHONY: x86-budget-proofs
x86-budget-proofs: x86-madd-proof x86-module-proofs x86-command-proofs
	lake -d x86 -R -K leanThreads=1 build DirectX86.BudgetFile DirectX86.CommandSites
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/CallFiles.olean x86/DirectX86/CallFiles.lean
	$(X86_LEAN) -R x86 -o x86/.lake/build/lib/lean/DirectX86/BudgetFiles.olean x86/DirectX86/BudgetFiles.lean
	$(X86_LEAN) --run tests/verified/AllAxioms.lean --only DirectX86.BudgetFiles DirectX86.CallFiles

# Keep the proof audits sequential. The fixed-input file checks and the
# module and register hosts share build/x86.
.PHONY: x86-check
x86-check:
	$(MAKE) x86-rattle
	$(MAKE) x86-object x86-scalars x86-state-proof x86-wasi-check -j1
	$(MAKE) x86-det-proof x86-det-plus-proof x86-budget-proofs x86-window-proofs x86-counted-proofs x86-commands-check x86-installed-proofs x86-word-sum-proof x86-verified-check -j1
	$(MAKE) x86-checked-cases x86-rec-add-proof x86-weighted-sum-proof x86-reset-sum-proof x86-mixed-sum-proof x86-max-plus-proof x86-mul-loop-proof x86-double-det-proof x86-score-proof -j1
	$(MAKE) x86-functions
	node x86/check-bodies.mjs build/x86
	$(MAKE) x86-examples

# Native Kalman traces, arithmetic and UART regressions, and an independent
# Fraction/Decimal reference. See Demos/Navigation/README.md for focused builds.
.PHONY: kalman kalman-wasm kalman-m7 kalman-qemu kalman-replay
kalman:
	mkdir -p build/kalman
	$(LEAN) --run tests/kalman/Cases.lean
	uv run tests/baremetal/uart_kalman.py --trace build/kalman/uart.txt
	$(LEAN) --run Library/Numerics/Filters/Kalman/Main.lean --bits >build/kalman/scalar.txt
	$(LEAN) --run Demos/Navigation/Main.lean --bits >build/kalman/navigation.txt
	uv run tests/kalman/reference.py build/kalman/scalar.txt build/kalman/navigation.txt

kalman-wasm:
	mkdir -p build/kalman
	lake -R -K leanThreads=1 build Library.Numerics.Filters.Kalman.Master Demos.Navigation.Master
	$(LEAN) --run tests/kalman/Emit.lean
	$(LEAN) tests/kalman/Files.lean
	$(MAKE) axioms-modules AUDIT_MODULES="Library.Numerics.Filters.Kalman.Master Demos.Navigation.Master"

# Compare the binary64 words of the two native traces and the Wasm exports with Node.
kalman-replay: kalman-wasm
	lake -R -K leanThreads=1 build Library.Numerics.Filters.Kalman.UartProof
	$(MAKE) kalman
	node tests/kalman/replay.mjs

kalman-m7:
	mkdir -p build/kalman
	lake -R -K leanThreads=1 build TestSupport.M7.KalmanStep
	$(LEAN) --run tests/kalman/Images.lean
	$(MAKE) axioms-modules AUDIT_MODULES="TestSupport.M7.KalmanStep"

kalman-qemu: kalman-m7
	uv run tests/baremetal/uart_kalman.py --image build/kalman/cmsdk.bin
