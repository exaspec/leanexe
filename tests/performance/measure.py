# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///

"""Measure checked Wasm files and optional native references on one Linux CPU."""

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
APPLICATIONS = {
    "compute": {15: 32, 64: 8},
    "histogram": {1000: 512, 4096: 256},
    **{k: {4096: 256, 131072: 32} for k in ("sumArray", "productArray", "xorArray")},
}
EXTRA = {
    **{name: {131072: 16} for name in (
        "fold.words", "fold.calls", "arrays.dot", "arrays.count", "libsearch.count",
        "enums.run", "enums.countGas", "fields.bookTotal", "multiPrecision.significant",
        "bignum.significant", "bignum3.significant", "bignumCalc.significant",
        "dancingLinks.nodeCount", "libmss.mss", "folds.productArray", "folds.xorArray")},
    "insert.sortInsert": {4096: 8},
    "bignumCalc.calcLine": {143: 256},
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
    if args.extra:
        profiles = ("O2", "O3", "Oruntime")
        names = dict.fromkeys(k.partition(".")[0] for k in EXTRA)
    elif args.levels:
        profiles = levels(args.level)
        names = ("lcg", "xorshift", "libsort", "gpt32", "drone", "randomHistogram", "libwordreductions")
    else:
        return artifacts(args.level, args.group_locals)
    variants, records = {k: {} for k in names}, {}
    for level in profiles:
        paths, records[level] = artifacts(level, False, names)
        for k in names:
            if records[level][k]["proofs"] != records[profiles[0]][k]["proofs"]:
                raise ValueError(f"{k}: proof names differ at {level}")
            variants[k][level] = paths[k][level]
    if args.extra:
        for key in EXTRA:
            module, export = key.split(".")
            proofs = records["Oruntime"][module]["proofs"]
            if not {export + ".implements", export + ".trapFree"}.issubset(proofs):
                raise ValueError(f"{key}: missing export proofs")
    return variants, records


def process_stats(line):
    tag, elapsed, peak, switches, faults = line.split()
    if tag != "process" or int(elapsed) <= 0 or int(peak) <= 0:
        raise ValueError(f"invalid process measurements: {line}")
    return {"process_ns": int(elapsed), "peak_kib": int(peak),
            "preemptions": int(switches), "minor_faults": int(faults)}


def timed(cmd, expected, calls, wasm):
    lines = output(OUT / "process", *cmd).splitlines()
    if wasm:
        *values, bench, init, process = lines
        result = "\n".join(values)
    else:
        result, bench, process = lines
    tag, count, total = bench.split()
    if result != expected or tag != "bench" or int(count) != calls or int(total) <= 0:
        raise ValueError(f"result or call count differs for {cmd}")
    row = dict(batch_ns=int(total), **process_stats(process))
    if wasm:
        tag, value = init.split()
        if tag != "init" or int(value) <= 0:
            raise ValueError(f"missing initialization time for {cmd}")
        row["init_ns"] = int(value)
    return row


def workload(line, files, native, inputs, extra=False, *, counts=None):
    module, export, kind, raw, expected = line.split("|")
    args = raw.split()
    paths = [Path(a.removeprefix("file-u64:")) for a in args if a.startswith("file-u64:")]
    for path in paths:
        inputs[str(path)] = info(path)
    name = module if export == "advance" else export
    n = paths[0].stat().st_size // 8 if paths else int(args[0].removeprefix("i64:"))
    if extra:
        name = f"{module}.{export}"
    if counts is None:
        counts = EXTRA if extra else CALLS | APPLICATIONS
    calls = counts[name][n]
    answer = expected
    if kind == "list:i64,i64,i64":
        a, b, c = expected.split()
        answer = f"{a}\n{b}\n{c}"
    counters, commands = {}, {}
    for label, path in files[module].items():
        *values, stats = output(HOST, "call-stats", path, export, kind, *args).splitlines()
        tag, allocs, frees = stats.split()
        if tag != "stats" or "\n".join(values) != answer:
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
    return f"{name}-{n}", row, commands, answer


def setup(parser):
    parser.add_argument("level", choices=LEVELS)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--group-locals", action="store_true")
    args = parser.parse_args()
    core = int(os.environ.get("BENCH_CORE", min(os.sched_getaffinity(0))))
    if getattr(args, "extra", False):
        if args.group_locals or args.level != "Oruntime":
            parser.error("--extra requires Oruntime with the standard Wasm encoding")
        block, default = 6, 12
    elif getattr(args, "levels", False):
        if args.group_locals:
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
    if len(keys) not in (2, 4):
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
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--native", action="store_true")
    modes.add_argument("--levels", action="store_true")
    modes.add_argument("--extra", action="store_true")
    parser.add_argument("--cc")
    parser.add_argument("--cflags")
    parser.add_argument("--rflags")
    args, core, pairs = setup(parser)
    files, records = candidates(args)
    env = environment(core, args)
    if args.extra:
        path, calls, mode = OUT / "extra.txt", EXTRA, "extra"
    elif args.levels:
        path, calls, mode = OUT / "levels.txt", CALLS | APPLICATIONS, "levels"
    else:
        path, calls, mode = OUT / "cases.txt", CALLS, "compare" if args.native else "wasm"
    inputs = {str(path): info(path)}
    cases, work = {}, {}
    for line in path.read_text().splitlines():
        key, row, commands, expected = workload(line, files, args.native, inputs, args.extra)
        if key in cases:
            raise ValueError(f"duplicate case {key}")
        cases[key] = row
        work[key] = commands, expected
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
    name = f"{args.level}-{mode}-{platform.machine()}-{core}"
    if args.group_locals:
        name += "-grouped"
    dest = OUT / f"{name}-{env['start'].replace(':', '')}.json"
    dest.with_suffix(".tmp").write_text(json.dumps(report, indent=2) + "\n")
    dest.with_suffix(".tmp").replace(dest)
    print(dest)


if __name__ == "__main__":
    main()
