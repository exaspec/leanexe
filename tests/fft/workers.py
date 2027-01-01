# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Synchronized calls on independent, pinned Wasmtime sessions."""

import argparse
from contextlib import ExitStack
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
from tempfile import TemporaryDirectory
import time

from files import FILES, OUT, digest
from modules import checked
from performance.measure import HOST, OUT as PERF, environment, info, output, process_stats

PROCESS = PERF / "process"
CALLS = 4


def send(p, msg):
    p.stdin.write(msg)
    p.stdin.flush()


def receive(p, kind):
    line = p.stdout.readline()
    if not line.startswith(kind + " "):
        raise ValueError(f"expected {kind}, got {line!r}")
    return [int(x) for x in line.split()[1:]]


def split(n, rows, k, src, root):
    slices = []
    for j in range(k):
        start, end = j*rows//k, (j+1)*rows//k
        limit = 4288 + (CALLS+1)*(32*n*(end-start) + 40*n + 280)
        if end <= start or limit > 65536*65535:
            raise ValueError("invalid partition")
        path = root/f"chunk-{j}.bin"
        raw = src[16*n*start:16*n*end]
        path.write_bytes(raw)
        slices.append((path, root/f"out-{j}.bin", len(raw)//8, limit))
    if b"".join(p.read_bytes() for p, *_ in slices) != src:
        raise ValueError("changed input")
    return slices


def run(module, n, command, driver, cpus, chunks, expected):
    with ExitStack() as stack:
        procs = []
        start = time.perf_counter_ns()
        try:
            for cpu in cpus:
                os.sched_setaffinity(0, {cpu})
                p = stack.enter_context(subprocess.Popen(
                    [PROCESS, HOST, "session", module], text=True, stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE))
                procs.append(p)
                send(p, "stats\n")
        finally:
            os.sched_setaffinity(0, {driver})
        for p in procs:
            if receive(p, "stats") != [0, 0]:
                raise ValueError("unexpected initial allocation counts")
        init = time.perf_counter_ns()-start
        after = f"call {command} 1\n"
        samples = []
        loads = []
        readbacks = []
        for i in range(CALLS+1):
            before = time.perf_counter_ns()
            for p, (path, *_) in zip(procs, chunks, strict=True):
                send(p, f"file-u64 0 {path}\narg-u64 {n}\narg-ptr 0\nstats\n")
            for p in procs:
                if receive(p, "stats") != [5*i+1, 3*i]:
                    raise ValueError("unexpected placement counts")
            loads.append(time.perf_counter_ns()-before)
            before = time.perf_counter_ns()
            for p in procs:
                send(p, after)
            results = [p.stdout.readline() for p in procs]
            samples.append(time.perf_counter_ns()-before)
            if any(len(s.split()) != 2 or s.split()[0] != "results" or
                   int(s.split()[1]) <= 0 for s in results):
                raise ValueError(results)
            before = time.perf_counter_ns()
            for p, (_, dest, _, _) in zip(procs, chunks, strict=True):
                send(p, f"save-u64 result:0 {dest}\n")
            for p, (_, _, words, _) in zip(procs, chunks, strict=True):
                if receive(p, "saved") != [words]:
                    raise ValueError("output length")
            merged = b"".join(dest.read_bytes() for _, dest, *_ in chunks)
            readbacks.append(time.perf_counter_ns()-before)
            if merged != expected:
                raise ValueError("wrong partitioned FFT")
        resources = []
        for p in procs:
            send(p, "stats\nmemory-size\ndone\n")
        for p, (*_, limit) in zip(procs, chunks, strict=True):
            a, r = receive(p, "stats")
            if (a, r) != (5*(CALLS+1), 3*(CALLS+1)):
                raise ValueError("unexpected final allocation counts")
            mem, = receive(p, "memory-size")
            usage = process_stats(p.stdout.readline())
            if p.stdout.readline() or p.wait() or mem > max(16, (limit+65535)//65536)*65536:
                raise ValueError("worker exit status, memory, or protocol")
            resources.append(dict(limit=limit, memory=mem, allocations=a, releases=r, **usage))
        return dict(init_ns=init, load_ns=loads, warmup_ns=samples[0], calls_ns=samples[1:],
                    readback_ns=readbacks, workers=resources)


def processors(args):
    allowed = os.sched_getaffinity(0)
    cpus = sorted(allowed)[:4] if args.cpus is None else [int(c) for c in args.cpus.split(",")]
    if len(cpus) != 4 or len(set(cpus)) != 4 or not set(cpus) <= allowed:
        raise ValueError("FFT_CPUS requires four distinct available CPU numbers")
    driver = args.driver
    if driver is None:
        driver = min(allowed.difference(cpus), default=cpus[-1])
    if driver not in allowed:
        raise ValueError("FFT_DRIVER_CPU is outside the process affinity mask")
    return driver, cpus


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cpus", help="four comma-separated worker CPU numbers")
    parser.add_argument("--driver", type=int)
    args = parser.parse_args()
    args.level, args.native = "fft-batch", False
    driver, cpus = processors(args)
    os.sched_setaffinity(0, {driver})
    env = environment(cpus[0], args)
    proof = checked("Simd")
    report = OUT / f"workers-{cpus[0]}.json"
    report.unlink(missing_ok=True)
    manifest = OUT / "workers.txt"
    shapes = [tuple(map(int, line.split("|"))) for line in manifest.read_text().splitlines()]
    if not shapes or len(set(shapes)) != len(shapes):
        raise ValueError("empty or duplicate partitioning case")
    with TemporaryDirectory(dir=OUT) as tmp:
        root = Path(tmp)
        module = root / "o3.cwasm"
        output(HOST, "compile", FILES["o3"], module)
        records = {}
        orders = list(itertools.permutations((1, 2, 4)))
        for n, rows in shapes:
            if rows < 4 or n & (n-1) or not 1 <= n <= 2**28 or 2*n*rows >= 2**62:
                raise ValueError("invalid width or size")
            for cmd in ("fftBatch", "ifftBatch"):
                key = f"workers-{n}-{rows}"
                inputs = [OUT/f"{key}-{f}.bin" for f in ("input", cmd)]
                hashes = [digest(path) for path in inputs]
                data, expected = [path.read_bytes() for path in inputs]
                if len(data) != 16*n*rows or len(expected) != len(data):
                    raise ValueError("unexpected length")
                runs = []
                for order in orders + orders[::-1]:
                    runs.append({k: run(module, n, cmd, driver, cpus[:k], split(n, rows, k, data, root),
                                        expected) for k in order})
                med = {k: statistics.median(sum(r[k]["calls_ns"])/CALLS for r in runs)
                       for k in (1, 2, 4)}
                print(n, rows, cmd, *(f"{m/1e6:.3f}" for m in med.values()), flush=True)
                if hashes != [digest(path) for path in inputs]:
                    raise ValueError("changed data")
                records[f"{cmd}-{n}-{rows}"] = dict(export=cmd, n=n, rows=rows, files=hashes,
                                                    runs=runs, median_ns=med)
    if (proof != checked("Simd") or info(HOST) != env["host"] or
            info(args.wasmtime / "lib/libwasmtime.so") != env["library"]):
        raise ValueError("changed code")
    report.write_text(json.dumps(dict(environment=env, driver=driver, cpus=cpus, modules=proof,
                                      calls=CALLS, cases=records), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    main()
