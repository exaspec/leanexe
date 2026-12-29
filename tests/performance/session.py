# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Time word reductions with a load per call, per cycle, or per Wasmtime session."""

import argparse
import gzip
from itertools import permutations
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from measure import HOST, OUT, artifacts, environment, info, process_stats

MODULE = "libwordreductions"
EXPORTS = ("sumArray", "productArray", "xorArray")
MODES = ("call", "cycle", "once", "repeat")


def references(path):
    groups = {}
    for line in path.read_text().splitlines():
        if not line.startswith(MODULE + "|"):
            continue
        _, name, kind, arg, value = line.split("|")
        if kind != "i64" or name not in EXPORTS or not arg.startswith("file-u64:"):
            raise ValueError(f"unexpected reduction: {line}")
        src = Path(arg.removeprefix("file-u64:"))
        answers = groups.setdefault(src, {})
        if name in answers:
            raise ValueError(f"duplicate {name} for {src}")
        answers[name] = int(value)
    if len(groups) != 2 or {p.stat().st_size for p in groups} != {32768, 1048576}:
        raise ValueError("expected arrays of 4096 and 131072 words")
    if any(set(answers) != set(EXPORTS) for answers in groups.values()):
        raise ValueError("incomplete reduction results")
    return groups


def commands(src, expected, cycles, mode):
    lines, answers = [], []
    loads = 0
    for _ in range(cycles):
        for name in EXPORTS:
            if not loads or mode == "call" or (mode == "cycle" and name == EXPORTS[0]):
                lines.append(f"file-u64 0 {src}")
                loads += 1
            lines.extend(("arg-ptr 0", f"call {name} 1"))
            answers.append(f"results {expected[name]}")
    lines.extend(("stats", "memory-size", "done"))
    if loads != {"call": 3 * cycles, "cycle": cycles, "once": 1, "repeat": 1}[mode]:
        raise ValueError(f"unexpected number of loads for {mode}")
    top = 4096 + loads * (src.stat().st_size + 56)
    memory = 65536 * max(16, (top + 65535) // 65536)
    answers.extend((f"stats {loads} 0", f"memory-size {memory}"))
    return "\n".join(lines) + "\n", answers


def run(wasm, path, expected):
    with path.open("rb") as script:
        job = subprocess.run([OUT / "process", HOST, "session", wasm], stdin=script,
                             stdout=subprocess.PIPE, text=True, check=True)
    *lines, elapsed = job.stdout.splitlines()
    if lines != expected:
        raise ValueError(f"{path.name}: expected {expected}, got {lines}")
    return process_stats(elapsed)


def sample(wasm, src, answers, cycles):
    scripts, trials = {}, []
    with TemporaryDirectory(dir=OUT) as td:
        for mode in MODES:
            script, expected = commands(src, answers, cycles, mode)
            (Path(td) / mode).write_text(script)
            scripts[mode] = {"commands": script, "expected": expected}
        orders = list(permutations(MODES))
        for trial in (orders, reversed(orders)):
            trials.append([{m: run(wasm, Path(td) / m, scripts[m]["expected"]) for m in order}
                           for order in trial])
    return {"source": str(src), "words": src.stat().st_size // 8, "cycles": cycles,
            "scripts": scripts, "trials": trials}


def summarize(case):
    rows = [r for trial in case["trials"] for r in trial]
    for mode in MODES:
        ms = median(row[mode]["process_ns"] for row in rows) / 1e6
        peak = median(row[mode]["peak_kib"] for row in rows)
        change = median(100 * (row["once"]["process_ns"] / row[mode]["process_ns"] - 1)
                        for row in rows)
        print(case["words"], case["cycles"], mode, f"{ms:.3f}", f"{peak:g}", f"{change:+.2f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.set_defaults(level="Oruntime", native=False)
    args = parser.parse_args()
    if os.environ.get("LEANEXE_HOST_PARALLEL_COMPILATION") != "0":
        parser.error("use WORKERS=1 for single-threaded Wasmtime compilation")
    core = int(os.environ.get("BENCH_CORE", min(os.sched_getaffinity(0))))
    os.sched_setaffinity(0, {core})
    env = environment(core, args)
    files, records = artifacts(args.level, False, (MODULE,))
    required = {f"{name}.{proof}" for name in EXPORTS for proof in ("implements", "trapFree")}
    if not required.issubset(records[MODULE]["proofs"]):
        raise ValueError("missing word reduction proofs")
    data = OUT / "session.txt"
    groups = references(data)
    here = Path("tests/performance")
    paths = [data, *groups, OUT / "process", here / "session.py", here / "Session.lean",
             Path("tests/TestSupport/WordSession.lean")]
    inputs = {str(p): info(p) for p in paths}
    cases = []
    print("words cycles load process_ms peak_KiB once_change_pct")
    for src, answers in groups.items():
        for cycles in (1, 8, 32):
            case = sample(files[MODULE][args.level], src, answers, cycles)
            summarize(case)
            cases.append(case)
    if (records != artifacts(args.level, False, (MODULE,))[1]
            or any(info(p) != inputs[str(p)] for p in paths)
            or env != dict(environment(core, args), start=env["start"])):
        raise ValueError("session files or environment changed during the run")
    report = {"environment": env, "artifacts": records, "inputs": inputs, "sessions": cases}
    name = f"session-{env['architecture']}-{core}-{env['start'].replace(':', '')}.json.gz"
    dest = OUT / name
    dest.with_suffix(".tmp").write_bytes(gzip.compress(json.dumps(report).encode(), mtime=0))
    dest.with_suffix(".tmp").replace(dest)
    print(dest)


if __name__ == "__main__":
    main()
