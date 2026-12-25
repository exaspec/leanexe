# /// script
# requires-python = ">=3.12"
# ///
"""Run NAME|EXPORT|RESULT|ARGS|EXPECTED[|LIVE[|MOST]] lines on the Wasmtime or native host.

Every requested export must run. --aligned selects the explicitly aligned native suite.
--complete checks executed modules against the registry, apart from the separate suites in
no-cases.txt. --report records per-export result and allocation check counts for a successful run.
--counters adds allocation and release totals and a digest of the counters on every normal return.
--precompile compiles each Wasm file once per run. Each call still uses a new process and store.
Usage: uv run tests/verified/cases.py [--native DIR [--aligned] | --precompile] [--wasm-dir DIR] [--complete] [--report FILE [--counters]]
"""
import argparse
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser()
host = parser.add_mutually_exclusive_group()
host.add_argument("--native", type=Path)
host.add_argument("--precompile", action="store_true")
parser.add_argument("--wasm-dir", type=Path, help="directory of the named Wasm artifacts")
parser.add_argument("--aligned", action="store_true")
parser.add_argument("--complete", action="store_true")
parser.add_argument("--report", type=Path)
parser.add_argument("--counters", action="store_true")
args = parser.parse_args()
if args.counters and (args.native or not args.report):
    parser.error("--counters requires a Wasmtime run with --report")
if args.native and args.wasm_dir:
    parser.error("--wasm-dir and --native cannot be combined")
wasm_dir = args.wasm_dir or Path("build/verified")
if args.aligned and not args.native:
    parser.error("--aligned requires --native")
if args.report:
    args.report.unlink(missing_ok=True)

registry = Path("tests/verified")
aligned = set(Path("tests/native/aligned-modules.txt").read_text().split()) if args.aligned else None
exports = {}
executed = Counter()
allocation_checks = Counter()
allocated = Counter()
released = Counter()
traps = Counter()
observations = {}
artifacts = {}
inputs = {}
failed = False
wasmtime = "build/tools/leanexe-wasmtime-host"
images = {}
with TemporaryDirectory(dir=wasm_dir) if args.precompile else nullcontext() as directory:
    for i, line in enumerate(sys.stdin, 1):
        fields = line.rstrip("\n").split("|")
        if not 5 <= len(fields) <= 7 or not all(fields[:3]):
            sys.exit(f"invalid case on line {i}")
        name, export, result, arguments, expected, live, most = (fields + ["", ""])[:7]
        if aligned is not None and name not in aligned:
            continue
        if most and not live or expected == "trap" and live:
            sys.exit(f"uncheckable allocation expectation on line {i}")
        if args.report:
            if name not in artifacts:
                path = args.native / name if args.native else wasm_dir / f"{name}.wasm"
                with path.open("rb") as file:
                    artifacts[name] = hashlib.file_digest(file, "sha256").hexdigest()
            if (name, export) not in inputs:
                inputs[name, export] = hashlib.sha256()
                if args.counters:
                    observations[name, export] = hashlib.sha256()
            inputs[name, export].update((line.rstrip("\n") + "\n").encode())
        mode = "call-stats" if live or (args.counters and expected != "trap") else "call"
        if args.native:
            if name not in exports:
                path = args.native / f"{name}.exports"
                if not path.is_file():
                    sys.exit(f"{name}: missing native export list {path}")
                exports[name] = set(path.read_text().splitlines())
            if export not in exports[name]:
                sys.exit(f"{name}: missing native export {export}")
            program = [args.native / name, mode]
        else:
            wasm = wasm_dir / f"{name}.wasm"
            if directory is not None:
                if name not in images:
                    # Only deserialize files created by this invocation of the host.
                    image = Path(directory) / f"{len(images)}.cwasm"
                    subprocess.run([wasmtime, "compile", wasm, image], check=True)
                    images[name] = image
                wasm = images[name]
            program = [wasmtime, mode, wasm]
        run = subprocess.run(program + [export, result, *arguments.split()], capture_output=True, text=True)
        executed[name, export] += 1
        lines = run.stdout.splitlines()
        if expected == "trap":
            ok = run.returncode == 2 and "wasm `unreachable` instruction executed" in run.stderr
            traps[name, export] += 1
        else:
            ok = run.returncode == 0
            if mode == "call-stats":
                stats = lines.pop().split() if lines else []
                ok = ok and len(stats) == 3 and stats[0] == "stats" and all(w.isdecimal() for w in stats[1:])
                if ok:
                    allocs, frees = map(int, stats[1:])
                    if args.counters:
                        allocated[name, export] += allocs
                        released[name, export] += frees
                        observations[name, export].update(f"{allocs} {frees}\n".encode())
                    if live:
                        allocation_checks[name, export] += 1
                        ok = allocs - frees == int(live) and (not most or allocs <= int(most))
            ok = ok and " ".join(lines) == expected
        if not ok:
            failed = True
            print(f"{name} {export} {arguments}: expected {expected}, live {live}, at most {most}: "
                  f"exit {run.returncode}, {run.stdout!r} {run.stderr.strip()}", file=sys.stderr)
if not executed:
    sys.exit("no cases executed")
if args.complete:
    registered = {line.split(":")[2] for line in (registry / "modules.txt").read_text().splitlines()}
    exempt = {line.split()[0] for line in (registry / "no-cases.txt").read_text().splitlines()}
    names = {name for name, _ in executed}
    required = registered if aligned is None else aligned
    missing, unknown = required - exempt - names, (names | required) - registered
    if missing or unknown:
        failed = True
        print(f"without cases: {sorted(missing)}; not registered: {sorted(unknown)}", file=sys.stderr)
if failed:
    sys.exit(1)
print(f"{executed.total()} cases executed on {len(executed)} exports, "
      f"{allocation_checks.total()} allocation checks")
if args.report:
    rows = [dict(module=m, export=f, cases=n, allocations=allocation_checks[m, f],
                 sha256=artifacts[m], casesSha256=inputs[m, f].hexdigest())
            for (m, f), n in sorted(executed.items())]
    if args.counters:
        for row in rows:
            key = row["module"], row["export"]
            row.update(allocCount=allocated[key], freeCount=released[key], traps=traps[key],
                       countersSha256=observations[key].hexdigest())
    args.report.write_text(json.dumps(rows, indent=2) + "\n")
