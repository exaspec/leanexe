# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check complete pairs and alternate timed calls on identical rows."""

import argparse
import json
from itertools import permutations
import os
from pathlib import Path
from statistics import median
import struct
from tempfile import TemporaryDirectory

from files import OUT, digest
from modules import SIMD, checked
from performance.measure import HOST, OUT as PERF, environment, info, output, process_stats, timed

PAIR = OUT / "simd"
O3 = SIMD["o3"]
SIZES = {16: 2048, 64: 1024, 256: 256, 1024: 128, 4096: 32, 16384: 8, 65536: 4}
LARGE = {65536: 16, 262144: 8, 1048576: 4}
ARITHMETIC = {k: SIMD[k] for k in ("scalar", "paired")}
ORDERS = list(permutations(["O3", *ARITHMETIC])) * 4


def inputs(n, action, single=False):
    kind = "single" if single else "simd"
    return [OUT / f"{kind}-{n}-{key}.bin" for key in ("data", action, "plan", "packed")]


def repacked(n):
    return OUT / f"single-{n}-repacked.bin"


def hashes(row):
    single = row.get("single", False)
    paths = inputs(row["n"], row["action"], single)
    if single:
        paths.append(repacked(row["n"]))
    return [digest(p) for p in paths]


def manifest(path, single):
    records = {}
    for line in path.read_text().splitlines():
        m, n, base, end, swaps, elapsed = map(int, line.split("|"))
        if not (0 <= m <= 26 and n == 1 << (m + int(single)) and base == 64 and n not in records):
            raise ValueError("invalid case list")
        records[n] = dict(stop=end + (8*n if single else 0), swaps=swaps, plan_ns=elapsed)
    return records


def workloads(single=False, large=False):
    records = manifest(OUT / ("single-inputs.txt" if single else "simd-inputs.txt"), single)
    if set(records) != {1 << i for i in range(int(single), 17)}:
        raise ValueError("incomplete case list")
    if large:
        extra = manifest(OUT / "large-inputs.txt", True)
        if not single or set(extra) != LARGE.keys() - records.keys():
            raise ValueError("incomplete large case list")
        records.update(extra)
        return {f"fft-{n}": prepare(n, "fft", records[n], True, calls) for n, calls in LARGE.items()}
    return {f"{act}-{n}": prepare(n, act, spec, single) for n, spec in records.items()
            for act in ("fft", "ifft", "round")}


def prepare(n, action, spec, single=False, calls=None):
    width = n//2 if single else n
    m = width.bit_length()-1
    data, expected, plan, packed = inputs(n, action, single)
    if calls is None:
        calls = SIZES.get(n, 1)
    row = dict(n=n, action=action, calls=calls, **spec, runs=[])
    if single:
        row["single"] = True
        if repacked(n).stat().st_size != 32*width:
            raise ValueError("incomplete intermediate result")
    else:
        row["o3_limit"] = 4288 + (calls+1)*(104*n+280)
        if row["o3_limit"] > 65536*65535:
            raise ValueError("pair outside the checked O3 range")
    if any(p.stat().st_size != 32*width for p in (data, expected, packed)):
        raise ValueError("incomplete data")
    offsets = bytearray()
    for i in range(width):
        j = int(f"{i:0{m}b}"[::-1], 2)
        if i < j:
            offsets.extend(struct.pack("<II", 64+32*i, 64+32*j))
    start = 16*(width//2)
    stop = start+len(offsets)
    last = 16*width if single else 0
    if plan.read_bytes()[start:stop] != offsets or plan.stat().st_size != stop+last:
        raise ValueError("plan disagrees with the bit-reversal permutation")
    end = 64+32*width+plan.stat().st_size
    if end != spec["stop"] or len(offsets) != spec["swaps"]*8 or end > 64+44*width+last:
        raise ValueError("plan length differs from Lean")
    return row | dict(hashes=hashes(row))


def vector(row, module):
    n, calls = row["n"], row["calls"]
    single = row.get("single", False)
    extra = ["--single", repacked(n)] if single else []
    line, proc = output(PERF / "process", PAIR, module, str(n), str(calls),
                        *inputs(n, row["action"], single), row["action"], *extra).splitlines()
    tag, count, end, pages, compile_ns, init, table, pack, total, unpack = line.split()
    if (tag != ("single" if single else "pair") or int(count) != calls or int(total) <= 0 or int(end) != row["stop"]
            or int(pages) != ((row["stop"]+65535)//65536)*65536):
        raise ValueError(line)
    return dict(batch_ns=int(total), pack_ns=int(pack), unpack_ns=int(unpack),
                memory_bytes=int(pages), table_ns=int(table), compile_ns=int(compile_ns),
                init_ns=int(init), **process_stats(proc))


def baseline(row, cached, dest, counters=False):
    single = row.get("single", False)
    data, expected, _, _ = inputs(row["n"], row["action"], single)
    name = row["action"] if single else row["action"]+"Batch"
    size = [] if single else ["i64:"+str(row["n"])]
    call = [name, f"file-u64:{dest}", *size, f"file-u64:{data}"]
    if counters:
        line = output(HOST, "call-stats", cached, *call)
        allocs = 4 if single and name == "fft" else 5
        if line != f"stats {allocs} {allocs-2}":
            raise ValueError(line)
        result = dict(allocations=allocs, releases=allocs-2)
    else:
        command = [HOST, "bench", cached, "60", str(row["calls"]), *call]
        result = timed(command, "", row["calls"], True)
    if digest(dest) != digest(expected):
        raise ValueError("O3 disagrees with Lean")
    dest.unlink()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    args.level, args.native = "paired", False
    env = environment(args.cpu, args)
    env["pair"] = info(PAIR)
    files = checked("Simd")
    rows = workloads()
    dest = OUT / (f"simd-{args.cpu}.json" if args.bench else "simd-check.json")
    dest.unlink(missing_ok=True)
    with TemporaryDirectory(dir=OUT) as scratch:
        result = Path(scratch) / "result.bin"
        cached = Path(scratch)/"fft.cwasm"
        output(HOST, "compile", O3, cached)
        for row in rows.values():
            if row["action"] != "round":
                row["stats"] = baseline(row, cached, result, True)
            row["tests"] = {k: vector(row, path) for k, path in ARITHMETIC.items()}
        for order in ORDERS if args.bench else ():
            for row in rows.values():
                if row["n"] not in SIZES or row["action"] == "round":
                    continue
                row["runs"].append({k: (baseline(row, cached, result) if k == "O3" else vector(row, ARITHMETIC[k]))
                                    for k in order})
    if (checked("Simd") != files or info(PAIR) != env["pair"]
            or info(HOST) != env["host"] or info(args.wasmtime/"lib/libwasmtime.so") != env["library"]):
        raise ValueError("changed artifacts")
    for key, row in rows.items():
        if row["hashes"] != hashes(row):
            raise ValueError("changed input")
        if not row["runs"]:
            continue
        t = {k: median(r[k]["batch_ns"] for r in row["runs"])/row["calls"] for k in ("O3", *ARITHMETIC)}
        t["packed"] = median(sum(r["paired"][k] for k in ("pack_ns","batch_ns","unpack_ns"))
                             for r in row["runs"])/row["calls"]
        row["median_ns"] = t
        print(key, *(round(t[k]/1000,3) for k in ("O3","scalar","paired","packed")),
              round(t["O3"]/t["paired"], 2), round(t["O3"]/t["packed"], 2), round(t["scalar"]/t["paired"], 2))
    total = sum((row["calls"]+1) * (1 + len(row["runs"])) for row in rows.values())
    print(f"{len(rows)} cases, {total} calls or round trips per prepared file")
    with dest.open("x") as f:
        json.dump(dict(environment=env, modules=files,
                       cases=rows), f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
