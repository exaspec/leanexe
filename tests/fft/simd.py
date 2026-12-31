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
ARITHMETIC = {k: SIMD[k] for k in ("scalar", "paired")}
ORDERS = list(permutations(["O3", *ARITHMETIC])) * 4


def inputs(n, action):
    return [OUT / f"simd-{n}-{key}.bin" for key in ("data", action, "plan", "packed")]


def workloads():
    records = {}
    for line in (OUT / "simd-inputs.txt").read_text().splitlines():
        m, n, base, end, swaps, elapsed = map(int, line.split("|"))
        if not (0 <= m <= 26 and n == 1 << m and base == 64 and n not in records):
            raise ValueError("invalid case list")
        records[n] = dict(stop=end, swaps=swaps, plan_ns=elapsed)
    if set(records) != {1 << i for i in range(17)}:
        raise ValueError("incomplete case list")
    return {f"{act}-{n}": prepare(n, act, spec) for n, spec in records.items()
            for act in ("fft", "ifft", "round")}


def prepare(n, action, spec):
    m = n.bit_length()-1
    data, expected, plan, packed = inputs(n, action)
    calls = SIZES.get(n, 1)
    limit = 4288 + (calls+1)*(104*n+280)
    if n != 1 << m or m > 26 or limit > 65536*65535:
        raise ValueError("pair outside the checked range")
    if any(p.stat().st_size != 32*n for p in (data, expected, packed)):
        raise ValueError("incomplete data")
    offsets = bytearray()
    for i in range(n):
        j = int(f"{i:0{m}b}"[::-1], 2)
        if i < j:
            offsets.extend(struct.pack("<II", 64+32*i, 64+32*j))
    if plan.read_bytes()[16*(n//2):] != offsets or plan.stat().st_size != 16*(n//2)+len(offsets):
        raise ValueError("plan disagrees with the bit-reversal permutation")
    end = 64+32*n+plan.stat().st_size
    if end != spec["stop"] or len(offsets) != spec["swaps"]*8 or end > 64+44*n:
        raise ValueError("plan length differs from Lean")
    return dict(n=n, action=action, calls=calls, o3_limit=limit, **spec,
                hashes=[digest(x) for x in inputs(n, action)], runs=[])


def vector(row, module):
    n, calls = row["n"], row["calls"]
    line, proc = output(PERF / "process", PAIR, module, str(n), str(calls),
                        *inputs(n, row["action"]), row["action"]).splitlines()
    tag, count, end, pages, compile_ns, init, table, pack, total, unpack = line.split()
    if (tag != "pair" or int(count) != calls or int(total) <= 0 or int(end) != row["stop"]
            or int(pages) != ((row["stop"]+65535)//65536)*65536):
        raise ValueError(line)
    return dict(batch_ns=int(total), pack_ns=int(pack), unpack_ns=int(unpack),
                memory_bytes=int(pages), table_ns=int(table), compile_ns=int(compile_ns),
                init_ns=int(init), **process_stats(proc))


def baseline(row, cached, dest, counters=False):
    data, expected, _, _ = inputs(row["n"], row["action"])
    call = [row["action"]+"Batch", f"file-u64:{dest}", "i64:"+str(row["n"]), f"file-u64:{data}"]
    if counters:
        line = output(HOST, "call-stats", cached, *call)
        if line != "stats 5 3":
            raise ValueError(line)
        result = dict(allocations=5, releases=3)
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
        if row["hashes"] != [digest(x) for x in inputs(row["n"], row["action"])]:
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
