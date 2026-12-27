# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Measure the files checked by make perf-inputs on one Linux CPU."""

import argparse
from datetime import UTC, datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess

OUT = Path("build/performance")
HOST = Path("build/tools/leanexe-wasmtime-host")
STANDARD = ("O0", "O1", "O2", "O3", "Os")
LEVELS = (*STANDARD, "Oruntime")
CALLS = {
    "lcg": {131072: 128, 1048576: 24},
    "xorshift": {131072: 128, 1048576: 24},
    "sortInsert": {1024: 64, 4096: 8},
    "linear32": {128: 128, 768: 16},
    "layerNorm32": {128: 128, 768: 32},
}
EXTRA = {
    "compute": {15: 32, 64: 8},
    "histogram": {1000: 512, 4096: 256},
    **{k: {4096: 256, 131072: 32} for k in ("sumArray", "productArray", "xorArray")},
}


def info(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def environment(core, args):
    cpu = Path(f"/sys/devices/system/cpu/cpu{core}")
    details = {p.name: p.read_text().strip() for p in [
        cpu / "regs/identification/midr_el1", cpu / "topology/thread_siblings_list",
        cpu / "cpufreq/scaling_governor", cpu / "cpufreq/scaling_max_freq",
        cpu / "cpufreq/scaling_min_freq"] if p.exists()}
    models = {line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
              if line.startswith("model name")}
    if models:
        details["models"] = sorted(models)
    env = {"start": datetime.now(UTC).isoformat(), "revision": output("git", "rev-parse", "HEAD"),
           "dirty": bool(output("git", "status", "--porcelain")), "cpu": core, "details": details,
           "architecture": platform.machine(), "linux": platform.release(), "python": platform.python_version(),
           "lean": output("lean", "--version"), "host": info(HOST), "wasmtime": args.wasmtime.name,
           "library": info(args.wasmtime / "lib/libwasmtime.so"), "level": args.level}
    if args.native:
        env.update(cc=output(args.cc, "--version").splitlines()[0], rustc=output("rustc", "--version"),
                   cc_flags=args.cflags, rust_flags=args.rflags, c=info(OUT / "c"), rust=info(OUT / "rust"))
    return env


def artifacts(level, grouped, names=("lcg", "xorshift", "libsort", "gpt32")):
    directory = Path("build/optimized") / level
    files, records = {}, {}
    for key in names:
        proof = json.loads((directory / f"{key}.proofs.json").read_text())
        if (proof["name"] != key or proof["level"] != level or
                not {"file", "equivalent", "implements"}.issubset(proof["proofs"])):
            raise ValueError(f"{key}: missing proof record for {level}")
        variants = {"canonical": Path(f"build/verified/{key}.wasm"), level: directory / f"{key}.wasm"}
        if grouped:
            group_dir = Path("build/grouped") / level
            receipt = json.loads((group_dir / f"{key}.proofs.json").read_text())
            after = receipt.pop("after")
            if receipt.pop("locals") != "grouped" or receipt != {k: v for k, v in proof.items() if k != "after"}:
                raise ValueError(f"{key}: mismatched source, recipe or proofs for grouped locals")
            proof["grouped"] = after
            variants["grouped"] = group_dir / f"{key}.wasm"
        fields = ("before", "after", "grouped") if grouped else ("before", "after")
        for path, field in zip(variants.values(), fields, strict=True):
            if info(path) != proof[field]:
                raise ValueError(f"{path}: file differs from the proof record")
            proof[field]["gzip_bytes"] = len(gzip.compress(path.read_bytes(), compresslevel=9, mtime=0))
        if grouped:
            del variants["canonical"]
        files[key] = variants
        records[key] = proof
    return files, records


def levels(base):
    return [base] + [k for k in STANDARD if k != base]


def candidates(args):
    if not args.levels:
        return artifacts(args.level, args.group_locals)
    names = ("lcg", "xorshift", "libsort", "gpt32", "drone", "randomHistogram", "libwordreductions")
    variants, records = {k: {} for k in names}, {}
    for level in levels(args.level):
        paths, records[level] = artifacts(level, False, names)
        for k in names:
            if records[level][k]["proofs"] != records[args.level][k]["proofs"]:
                raise ValueError(f"{k}: proof names differ at {level}")
            variants[k][level] = paths[k][level]
    return variants, records


def process_stats(line):
    tag, elapsed, peak, switches, faults = line.split()
    if tag != "process" or int(elapsed) <= 0 or int(peak) <= 0:
        raise ValueError(f"invalid process measurements: {line}")
    return {"process_ns": int(elapsed), "peak_kib": int(peak),
            "preemptions": int(switches), "minor_faults": int(faults)}


def timed(cmd, expected, calls, wasm):
    result, bench, *init, process = output(OUT / "process", *cmd).splitlines()
    tag, count, total = bench.split()
    if result != expected or tag != "bench" or int(count) != calls or int(total) <= 0:
        raise ValueError(f"result or call count differs for {cmd}")
    row = dict(batch_ns=int(total), **process_stats(process))
    if wasm:
        [line] = init
        tag, value = line.split()
        if tag != "init":
            raise ValueError(f"missing initialization time for {cmd}")
        row["init_ns"] = int(value)
    elif init:
        raise ValueError(f"extra native output for {cmd}")
    return row


def workload(line, files, native, inputs):
    module, export, kind, raw, expected = line.split("|")
    args = raw.split()
    paths = [Path(a.removeprefix("file-u64:")) for a in args if a.startswith("file-u64:")]
    for path in paths:
        inputs[str(path)] = info(path)
    name = module if export == "advance" else export
    n = paths[0].stat().st_size // 8 if paths else int(args[0].removeprefix("i64:"))
    calls = (CALLS | EXTRA)[name][n]
    counters, commands = {}, {}
    for label, path in files[module].items():
        result, stats = output(HOST, "call-stats", path, export, kind, *args).splitlines()
        tag, allocs, frees = stats.split()
        if tag != "stats" or result != expected:
            raise ValueError(f"{path} {export}: single call disagrees with Lean or lacks counts")
        counters[label] = {"allocations": int(allocs), "frees": int(frees)}
        commands[label] = [HOST, "bench", path, "60", str(calls), export, kind, *args]
    if len({(v["allocations"], v["frees"]) for v in counters.values()}) != 1:
        raise ValueError(f"{module} {export}: allocation counters differ")
    if native:
        for ref in ("c", "rust"):
            commands[ref] = [OUT / ref, name, str(n), str(calls), *(paths or [args[1].removeprefix("i64:")])]
    row = {"module": module, "export": export, "n": n, "args": args, "calls": calls,
           "result_sha256": hashlib.sha256(expected.encode()).hexdigest(), "counters": counters, "runs": []}
    return f"{name}-{n}", row, commands, expected


def setup(parser):
    parser.add_argument("level", choices=LEVELS)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--group-locals", action="store_true")
    args = parser.parse_args()
    core = int(os.environ.get("BENCH_CORE", min(os.sched_getaffinity(0))))
    if getattr(args, "levels", False):
        if args.native or args.group_locals:
            parser.error("--levels requires the standard Wasm encoding without native references")
        block = default = 2 * len(levels(args.level))
    else:
        block, default = 4, 12
    pairs = int(os.environ.get("BENCH_PAIRS", default))
    if pairs < block or pairs % block:
        parser.error(f"BENCH_PAIRS must be a positive multiple of {block}")
    if os.environ.get("LEANEXE_HOST_PARALLEL_COMPILATION") != "0":
        parser.error("use WORKERS=1 for single-threaded Wasmtime compilation")
    os.sched_setaffinity(0, {core})
    return args, core, pairs


def order(labels, index, i):
    keys = list(labels)
    if len(keys) > 4:
        # Each level occupies each position twice and follows every other level twice.
        offsets = [(j + 1) // 2 if j % 2 else -(j // 2) for j in range(len(keys))]
        keys = [keys[(index + i // 2 + j) % len(keys)] for j in offsets]
        return keys[::-1] if i % 2 else keys
    if i % 4 >= 2:
        keys = keys[2:] + keys[:2]
    if i % 2:
        keys = [k for j in range(0, len(keys), 2) for k in reversed(keys[j:j+2])]
    return keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--levels", action="store_true")
    parser.add_argument("--cc")
    parser.add_argument("--cflags")
    parser.add_argument("--rflags")
    args, core, pairs = setup(parser)
    files, records = candidates(args)
    env = environment(core, args)
    path = OUT / ("levels.txt" if args.levels else "cases.txt")
    inputs = {str(path): info(path)}
    cases, work = {}, {}
    for line in path.read_text().splitlines():
        key, row, commands, expected = workload(line, files, args.native, inputs)
        if key in cases:
            raise ValueError(f"duplicate case {key}")
        cases[key] = row
        work[key] = commands, expected
    calls = CALLS | EXTRA if args.levels else CALLS
    if set(cases) != {f"{name}-{n}" for name, sizes in calls.items() for n in sizes}:
        raise ValueError("incomplete performance cases")
    for index, (key, row) in enumerate(cases.items()):
        commands, expected = work[key]
        for i in range(pairs):
            run = {k: timed(commands[k], expected, row["calls"], k in row["counters"])
                   for k in order(commands, index, i)}
            row["runs"].append(run)
        print(key, *(f"{k} {median(r[k]['batch_ns'] for r in row['runs']) / row['calls']:.0f} ns"
                     for k in commands), flush=True)
    if (records != candidates(args)[1] or any(info(Path(p)) != meta for p, meta in inputs.items())
            or info(HOST) != env["host"] or info(args.wasmtime / "lib/libwasmtime.so") != env["library"]
            or (args.native and any(info(OUT / k) != env[k] for k in ("c", "rust")))):
        raise ValueError("benchmark files changed during the run")
    report = {"environment": env, "artifacts": records, "inputs": inputs, "cases": cases}
    mode = "levels" if args.levels else "compare" if args.native else "wasm"
    name = f"{args.level}-{mode}-{platform.machine()}-{core}"
    if args.group_locals:
        name += "-grouped"
    dest = OUT / f"{name}-{env['start'].replace(':', '')}.json"
    dest.with_suffix(".tmp").write_text(json.dumps(report, indent=2) + "\n")
    dest.with_suffix(".tmp").replace(dest)
    print(dest)


if __name__ == "__main__":
    main()
