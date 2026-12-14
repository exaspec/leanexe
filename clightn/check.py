# /// script
# requires-python = ">=3.12"
# ///
"""The reference semantics N (clightn/README.md) against a CompCert 3.18 tree with built proofs and
clightgen.  clightn/emit.lean writes each program of INSTANCES as C, with a bare-metal program's
output bytes; the tree's clightgen prints it as a Coq file, from which clightn/clightgen.py writes
the instance, and clightn/nsx.py renders N and the instances in Rocq and in Lean.  coqc compiles
clightn/rocq/*.v, rocq/Clight2Asm.v, the Coq files, the renderings, and a reader NRead.v that prints
what Rocq elaborated, with the load paths of the tree's _CoqProject.  Lean compiles each instance's
rendering and elaborates clightn/lean/NAME.lean, which proves the instance's statement and prints
what Lean elaborated.  nsx.py compares both printouts with the specification for each instance and
lists the floating-point equations that the step between the provers assumes.  With --mutations,
the errors that nsx.py mutate plants in copies of the renderings and proofs, of N and of each
instance, must be the errors that the comparison reports.

Usage: uv run clightn/check.py [--mutations] [--instance NAME] COMPCERT_TREE
Needs coqc and the tree's clightgen.
"""
import argparse
import glob
import os
from pathlib import Path
import shutil
import subprocess
import sys

# The instances: each program, the form of its statement, and for a bare-metal program the result
# and, when its entry may abort, the code of unreachable (clightn/clightgen.py).
INSTANCES = [("gcd", "terminates", ["0"]), ("crc32", "terminates", ["0", "1"]), ("sha256", "terminates", ["0", "1"]),
             ("euler", "terminates", ["0", "1"]), ("depth", "terminates", ["0", "1"]), ("sha", "reads", []),
             ("ctl", "reacts", []), ("echo", "reacts", []), ("deadline", "reacts", []), ("records", "reacts", []),
             ("gateway", "reacts", [])]
SPEC = "clightn/N.nsx"
parser = argparse.ArgumentParser()
parser.add_argument("--mutations", action="store_true")
parser.add_argument("--instance", choices=[n for n, _, _ in INSTANCES])
parser.add_argument("tree", metavar="COMPCERT_TREE")
args = parser.parse_args()
tree = os.path.abspath(args.tree)
mutations = args.mutations
work = os.path.abspath("build/clightn" if not args.instance else f"build/clightn-{args.instance}")
if args.instance:
    INSTANCES = [entry for entry in INSTANCES if entry[0] == args.instance]
    print(f"clightn: focused check of {args.instance} only", flush=True)
words = (Path(tree) / "_CoqProject").read_text().split()
# N.nsx names Archi.aarch64 explicitly. The reader compares the sorts and constants
# of the floating-point equations, not their effects on NaN payloads on another target.
# Check both the compiler configuration and Rocq imports before resetting work.
settings = dict(line.split("=", 1) for line in (Path(tree) / "compcert.ini").read_text().splitlines()
                if "=" in line)
if (settings.get("arch") != "aarch64" or settings.get("endianness") != "little"
        or not any(words[i:i + 3] == ["-R", "aarch64", "compcert.aarch64"] for i in range(len(words)))):
    sys.exit("clightn: N requires a little-endian AArch64 CompCert tree and matching Rocq imports. "
             "For x86-64, use make clight-rocq CLIGHT_ARCH=x86_64 with matching tools.")
flags = []
while words:
    flags += ["-R", f"{tree}/{words[1]}", words[2]] if words[0] == "-R" else [words[0]]
    words = words[3:] if words[0] == "-R" else words[1:]
flags += ["-Q", ".", ""]


def sh(*command, **kw):
    return subprocess.run(command, check=True, **kw)


def nsx(*args, **kw):
    return sh("uv", "run", "clightn/nsx.py", *args, **kw)


def mutate(*args):
    return nsx("mutate", *args, capture_output=True, text=True).stdout.strip()


def rocq(out, base, reader, specs, files):
    """Compiles FILES and the reader of SPECS in work/OUT, after the sources, the generated files,
    the compiled files of work/rocq when BASE, and the planted files of work/planted/OUT."""
    d = f"{work}/{out}"
    os.makedirs(d, exist_ok=True)
    for f in glob.glob("clightn/rocq/*.v") + ["rocq/Clight2Asm.v"] + generated:
        if os.path.basename(f) in files:
            shutil.copy(f, d)
    for f in glob.glob(f"{work}/rocq/*.vo") if base else []:
        shutil.copy(f, d)
    for f in glob.glob(f"{work}/planted/{out}/*.v"):
        shutil.copy(f, d)
    nsx("rocq-reader", specs, f"{d}/NRead.v", *reader)
    for f in [*files, "NRead.v"]:
        sh("coqc", *flags, f, cwd=d, stdout=subprocess.DEVNULL)


def lean(file, out):
    """Elaborates FILE, which runs the reader, with its printout in OUT and the compiled renderings
    of the instances on the load path."""
    with open(f"{out}.log", "wb") as log:
        sh("lake", "env", "sh", "-c", 'LEAN_PATH="$LEAN_PATH:$GEN" exec lean -j1 "$0"', file, stdout=log,
           env={**os.environ, "CLIGHTN_OUT": out, "GEN": f"{work}/lean"})


shutil.rmtree(work, ignore_errors=True)
for d in ("rocq", "render", "lean", "planted"):
    os.makedirs(f"{work}/{d}")
names = [n for n, _, _ in INSTANCES]
caps = {n: n[0].upper() + n[1:] for n in names}
generated = [f for n in names for f in (f"{work}/{n}/{n}.v", f"{work}/{n}/N{caps[n]}Spec.v")]
proofs = ["NBase.v", "NSpec.v", "NProof.v", "Clight2Asm.v", "NExec.v", "NExport.v", "NInst.v"] + [
    f for n in names for f in (f"{n}.v", f"N{caps[n]}Spec.v", f"N{caps[n]}.v")]
for n in names:
    os.makedirs(f"{work}/{n}")
    os.makedirs(f"{work}/lean/ClightN{caps[n]}")
specs = ",".join([SPEC] + [f"{work}/{n}/{caps[n]}.nsx" for n in names])
sh("lake", "env", "lean", "-j1", "--run", "clightn/emit.lean", work, *names)
for n, form, extra_args in INSTANCES:
    c = caps[n]
    sh(f"{tree}/clightgen", f"{n}.c", cwd=f"{work}/{n}")
    extra = [form, open(f"{work}/{n}/{n}.bytes").read(), *extra_args] if form == "terminates" else [form]
    sh("uv", "run", "clightn/clightgen.py", f"{work}/{n}/{n}.v", f"{work}/{n}/{c}.nsx", n, f"N{c}Spec", f"N{c}.{n}_asm",
       *extra)
nsx("render", specs, ",".join([f"{work}/render/NSpec.v"] + [f"{work}/{n}/N{caps[n]}Spec.v" for n in names]),
    ",".join([f"{work}/render/Spec.lean"] + [f"{work}/lean/ClightN{caps[n]}/{caps[n]}Spec.lean" for n in names]))
rocq("rocq", False, [], specs, proofs)
# Compare each instance as soon as it is ready. Leave the largest proof to the end
# so a machine that runs out of memory on Euler still gets the other diagnostics.
for n in sorted(names, key=lambda name: name == "euler"):
    c = caps[n]
    if n == "euler":
        # The error planted in euler_terminates does not change solve_four.
        # Check the loop once per run, before loading the large generated instance.
        steps = f"{work}/lean/ClightNEuler/EulerSteps"
        shutil.copy("clightn/lean/EulerSteps.lean", f"{steps}.lean")
        sh("lake", "env", "lean", "-j1", "-R", f"{work}/lean", "-o", f"{steps}.olean", f"{steps}.lean")
    sh("lake", "env", "lean", "-j1", "-R", f"{work}/lean", "-o", f"{work}/lean/ClightN{c}/{c}Spec.olean",
       f"{work}/lean/ClightN{c}/{c}Spec.lean")
    lean(f"clightn/lean/{c}.lean", f"{work}/lean-{n}.out")
    nsx("check", f"{SPEC},{work}/{n}/{caps[n]}.nsx", f"{work}/rocq", f"{work}/lean-{n}.out")
nsx("equations", SPEC)

if mutations:
    lean("clightn/read.lean", f"{work}/lean-n.out")
    plants = [("lean", "lean-spec", "LeanExe/Native/ClightN/Spec.lean", SPEC, None, "renderings", [], []),
              ("lean", "lean-proof", "LeanExe/Native/ClightN/Leaf.lean", SPEC, None, "proofs", [], []),
              ("rocq", "rocq-spec", "clightn/rocq/NSpec.v", SPEC, f"{work}/lean-n.out", "renderings", [],
               ["NBase.v", "NSpec.v"]),
              ("rocq", "rocq-proof", "clightn/rocq/NProof.v", SPEC, f"{work}/lean-n.out", "proofs", [],
               ["NBase.v", "NSpec.v", "NProof.v"])]
    for n, form, _ in INSTANCES:
        c, ispecs, out = caps[n], f"{SPEC},{work}/{n}/{caps[n]}.nsx", f"{work}/lean-{n}.out"
        plants += [("lean", f"lean-{n}", f"{work}/lean/ClightN{c}/{c}Spec.lean", ispecs, None, "renderings", [form], []),
                   ("lean", f"lean-{n}-proof", f"clightn/lean/{c}.lean", ispecs, None, "proofs", [form], []),
                   ("rocq", f"rocq-{n}", f"{work}/{n}/N{c}Spec.v", ispecs, out, "renderings", [form],
                    ["NBase.v", "NSpec.v", f"N{c}Spec.v"]),
                   ("rocq", f"rocq-{n}-proof", f"clightn/rocq/N{c}.v", ispecs, out, "instance", [form], [f"N{c}.v"])]
    for prover, group, src, gspecs, out, scope, form, files in plants:
        proofs_flag = [] if scope != "renderings" else ["--no-proofs"]
        if prover == "lean":
            keys = mutate(group, src, f"{work}/planted/{group}.lean", *form)
            lean(f"{work}/planted/{group}.lean", f"{work}/planted/{group}.out")
            nsx("check", gspecs, f"{work}/rocq", f"{work}/planted/{group}.out", *proofs_flag, "--expect", keys)
        else:
            os.makedirs(f"{work}/planted/{group}")
            keys = mutate(group, src, f"{work}/planted/{group}/{os.path.basename(src)}", *form)
            rocq(group, scope == "instance", proofs_flag, gspecs, files)
            nsx("check", gspecs, f"{work}/{group}", out, *proofs_flag, "--expect", keys)
