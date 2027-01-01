# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Measure the checked numerical files and two same-order native references."""

import argparse
from datetime import UTC, datetime
import gzip
import json
import os
from pathlib import Path
from statistics import median
import struct
import sys
from tempfile import TemporaryDirectory

from cases import CALLS, FILES, OUT, REUSE, checked, inputs

sys.path.insert(0, str(Path("tests/performance").resolve()))
from measure import CALLS as COUNTS, environment, info, order, output, process_stats

PROCESS = OUT.parent / "process"
CASES = OUT.parent / "cases.txt"
NATIVE = {name: OUT / name for name in ("c", "rust")}


def commands(line, work):
    _, entry, _, _, _ = line.split("|")
    n, t, x, y, b, ref = inputs(line, work)
    calls = COUNTS[entry][n]
    norm = entry == "layerNorm32"
    if t != (struct.unpack("<I", struct.pack("<f", n))[0] if norm else n):
        raise ValueError(f"unexpected shape for {entry}")
    paths = (x, y, b, ref)
    if [p.stat().st_size for p in paths] != [8*n, 8*n if norm else 8*n*n, 8*n, 8*n]:
        raise ValueError(f"unexpected input sizes for {entry}")
    top = 4096 + (calls + 1) * (sum(p.stat().st_size for p in paths) + 4*56)
    if top > 65536*65535:
        raise ValueError("insufficient Wasm heap for warmup and timed calls")
    trials = {}
    for mode in ("fresh", "resident", "reuse"):
        variants = {"shared": REUSE["reuse"]} if mode == "reuse" else FILES
        for name, wasm in variants.items():
            trials[f"{mode}/{name}"] = [CALLS, wasm, mode, entry, str(calls), str(n), str(t), *paths]
        trials[f"{mode}/control"] = trials[f"{mode}/shared"]
        for name, path in NATIVE.items():
            trials[f"{mode}/{name}"] = [path, mode, entry, str(calls), str(n), *paths]
    return dict(entry=entry, n=n, calls=calls, inputs=[info(p) for p in paths], rows=[]), trials


def sample(cmd, expected):
    line, process = output(PROCESS, *cmd).splitlines()
    tag, count, *data = line.split()
    if tag != ("calls" if cmd[0] == CALLS else "native") or int(count) != expected:
        raise ValueError(f"unexpected measurement {line}")
    fields = ("compile_ns", "init_ns", "initial_load_ns", "placement_ns", "batch_ns",
              "allocations", "frees", "memory_bytes") if tag == "calls" else ("placement_ns", "batch_ns")
    result = dict(zip(fields, map(int, data), strict=True))
    if result["batch_ns"] <= 0:
        raise ValueError(f"invalid timing {line}")
    return result | process_stats(process)


def trial(line, work, index, blocks):
    case, trials = commands(line, work)
    rounds = [order(trials, index, i) for i in range(2 * len(trials))]
    for block in range(blocks):
        for sequence in (reversed(rounds) if block % 2 else rounds):
            case["rows"].append({k: sample(trials[k], case["calls"]) for k in sequence})
    for k in trials:
        ns = median(row[k]["batch_ns"] for row in case["rows"]) / case["calls"]
        print(case["entry"], case["n"], k, f"{ns:.1f} ns/call", flush=True)
    return case


def metadata(args):
    env = environment(args.cpu, args)
    env.update(host=info(CALLS), process=info(PROCESS), cases=info(CASES),
               cc=output(args.cc, "--version").splitlines()[0], rustc=output("rustc", "--version"),
               cc_flags=args.cflags, rust_flags=args.rflags, **{k: info(p) for k, p in NATIVE.items()})
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cc", required=True)
    parser.add_argument("--cflags", required=True)
    parser.add_argument("--rflags", required=True)
    parser.add_argument("--cpu", type=int, default=int(os.getenv("BENCH_CORE", min(os.sched_getaffinity(0)))))
    parser.add_argument("--blocks", type=int, default=2)
    parser.set_defaults(level="O3", native=False)
    args = parser.parse_args()
    if args.blocks < 1:
        parser.error("--blocks must be positive")
    os.sched_setaffinity(0, {args.cpu})
    proofs, env = checked(), metadata(args)
    lines = [line for line in CASES.read_text().splitlines() if line.startswith("gpt32|")]
    with TemporaryDirectory(dir=OUT) as tmp:
        results = [trial(line, Path(tmp), i, args.blocks) for i, line in enumerate(lines)]
    if sorted((r["entry"], r["n"]) for r in results) != [
            (name, n) for name in ("layerNorm32", "linear32") for n in (128, 768)]:
        raise ValueError("unexpected benchmark cases")
    after = metadata(args)
    if checked() != proofs or after != env | {"start": after["start"]}:
        raise ValueError("the proof, binary, or environment changed during measurement")
    report = dict(environment=env, proofs=proofs, blocks=args.blocks, results=results, end=datetime.now(UTC).isoformat())
    dst = OUT / f"times-{env['architecture']}-{args.cpu}.json.gz"
    dst.with_suffix(".tmp").write_bytes(gzip.compress(json.dumps(report).encode(), mtime=0))
    dst.with_suffix(".tmp").replace(dst)
    print(dst)


if __name__ == "__main__":
    main()
