# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check both native functions, replay the proofs, and compare calls with Lean."""

import json
from pathlib import Path
from platform import machine
import subprocess
import sys
from time import monotonic_ns

sys.path.insert(0, str(Path("tests/performance").resolve()))
from measure import info, timed

OUT = Path("build/registers")
TEST = OUT / "run"
CASES = OUT / "inputs.txt"
CHECK = OUT / "checked.json"
X86 = machine() == "x86_64"
IMPLEMENTATIONS = ("compiled", "register", "c", "rust")


def artifacts():
    names = ["compiled.wasm", "compiled.o"] if X86 else ["compiled.bin"]
    return {name: info(OUT / name) for name in ["register.bin", "run", "rust.o", "inputs.txt", *names]}


def inputs():
    rows = [line.split() for line in CASES.read_text().splitlines()]
    if len(rows) != 55 or len({tuple(r[:5]) for r in rows}) != 55:
        raise ValueError("incomplete register cases")
    sizes = [int(r[2]) for r in rows if r[0] != "1"]
    if sizes != [0, 1, 16, 256, 4096, 65536, 1048576]:
        raise ValueError("wrong timed lengths")
    return rows


def run(*args):
    start = monotonic_ns()
    subprocess.run(args, check=True)
    return (monotonic_ns() - start) / 1e9


def execute(label, row):
    impl = "register" if label == "control" else label
    return timed([TEST, impl, *row], row[-1], int(row[0]), False)


def main(modules):
    CHECK.unlink(missing_ok=True)
    files = artifacts()
    mod = "DirectX86.RegisterLoopFile" if X86 else "TestSupport.RegisterLoop.ArmFile"
    root = Path("x86" if X86 else "tests")
    dest = Path("x86" if X86 else ".") / ".lake/build/lib/lean"
    path = Path(*mod.split("."))
    source = root / path.with_suffix(".lean")
    obj = dest / path.with_suffix(".olean")
    lean = ["lean", "-j1", "-s", "65536"]
    seconds = dict(proof=run(*lean, "-R", root, "-o", obj, source))
    proof = info(obj)
    seconds["replay"] = run("uv", "run", "tests/verified/replay.py", "1", *modules, mod)
    seconds["axioms"] = run(*lean, "--run", "tests/verified/AllAxioms.lean", "--only", *modules, mod)
    seconds["statements"] = run(*lean, "--run", "tests/performance/registers/Audit.lean", mod)
    rows = inputs()
    for row in rows:
        for name in IMPLEMENTATIONS:
            execute(name, row)
    if files != artifacts() or proof != info(obj):
        raise ValueError("files changed during verification")
    record = dict(architecture=machine(), files=files, module=mod, proof=proof, seconds=seconds,
                  cases=len(rows), implementations=IMPLEMENTATIONS)
    CHECK.write_text(json.dumps(record, indent=2) + "\n")
    print(f"{len(rows)} cases per implementation, {len(IMPLEMENTATIONS)} implementations, {CHECK}")


if __name__ == "__main__":
    main(sys.argv[1:])
