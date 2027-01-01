# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Compare the GB10 and Lean at every stage of the checked radix-two FFT."""

import argparse
from datetime import UTC, datetime
import hashlib
import json
import os
from pathlib import Path
import platform
from statistics import median
import struct
import sys
from tempfile import TemporaryDirectory

from files import OUT
from modules import GROUPS, checked
from performance.measure import info, output, process_stats
from transpose import CUDA, assemble

PTX = GROUPS["Radix"]["ptx"]
GATHER = GROUPS["Radix"]["gather"]
RUN = OUT / "radix"
PROCESS = Path("build/performance/process")
SIZES = {16: 256, 64: 256, 256: 128, 1024: 128, 4096: 64, 16384: 32,
         65536: 16, 262144: 8, 1048576: 4}
IMAGES = ("jit", "cubin", "gather_jit", "gather_cubin")
VARIANTS = ("jit", "cubin", "control", "gather_jit", "gather_cubin", "gather_control")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inputs(m, n):
    names = ["input", "plan", "stages", "indices"]
    paths = [OUT / f"radix-{n}-{s}.bin" for s in names]
    lengths = [16*n, 16*(n//2 + m), 16*n*(m+1), 8*(n//2)]
    if [p.stat().st_size for p in paths] != lengths:
        raise ValueError(f"wrong sizes at {n}")
    with paths[1].open("rb") as f:
        f.seek(16*(n//2))
        for j in range(m):
            if struct.unpack("<QQ", f.read(16)) != ((1 << j)-1, 1 << (m-1-j)):
                raise ValueError(f"wrong mask or stride at {n}, stage {j}")
    with paths[2].open("rb") as f:
        permuted = hashlib.sha256(f.read(16*n)).hexdigest()
        f.seek(16*n*m)
        final = hashlib.sha256(f.read(16*n)).hexdigest()
    hashes = {k: digest(p) for k, p in zip(names, paths)}
    return paths, dict(**hashes, permuted=permuted, result=final)


def run_case(cubin, first, bench, m, n, blocks, block, plan_ns, lean_indices_ns):
    if (n != 1 << m or block != 1 << min(8, max(0, m-1)) or
            blocks * block != max(n//2, 1)):
        raise ValueError(f"unexpected grid at {m}")
    paths, before = inputs(m, n)
    calls = SIZES.get(n, 1) if bench else 1
    log = output(PROCESS, RUN, PTX, cubin, GATHER, first, str(n), str(blocks), str(block),
                 str(calls), *paths)
    setup, *lines, end, proc = log.splitlines()
    if end != f"checked {m}" or before != inputs(m, n)[1]:
        raise ValueError(f"incomplete check or changed inputs at {n}")
    tag, *values = setup.split()
    fields = ("indices_ns", "context_ns", "setup_ns", "table_setup_ns", "device_bytes",
              "pinned_bytes", "table_bytes")
    details = dict(zip(fields, map(int, values), strict=True))
    if (tag != "setup" or details["device_bytes"] != 3*16*n + 16*(n//2 + m) or
            details["pinned_bytes"] != 32*n or details["table_bytes"] != 8*(n//2)):
        raise ValueError(setup)
    for index, name in enumerate(IMAGES):
        line = lines[index]
        tag, idx, elapsed, registers, local = line.split()
        if tag != "load" or int(idx) != index:
            raise ValueError(line)
        details[name] = dict(load_ns=int(elapsed), registers=int(registers), local_bytes=int(local))

    rounds = [{} for _ in range(4*len(VARIANTS) if calls > 1 else 0)]
    for line in lines[len(IMAGES):]:
        tag, *values = line.split()
        r, idx, resident, elapsed, packing, event = map(int, values)
        if (tag != "time" or not 0 <= r < len(rounds) or not 0 <= idx < len(VARIANTS) or elapsed <= 0 or
                (resident, packing > 0, event > 0) not in {(1, False, True), (0, True, False)}):
            raise ValueError(line)
        key = VARIANTS[idx] + ("_resident" if resident else "_full")
        if key in rounds[r]:
            raise ValueError(f"duplicate {key} in round {r}")
        rounds[r][key] = dict(batch_ns=elapsed, packing_ns=packing, event_ns=event)
    if any(len(r) != 2*len(VARIANTS) for r in rounds):
        raise ValueError(f"missing timing for {n}")
    row = dict(n=n, m=m, blocks=blocks, block=block, calls=calls, hashes=before,
               plan_ns=plan_ns, lean_indices_ns=lean_indices_ns, **details, **process_stats(proc), rounds=rounds)
    if rounds:
        times = {key: median(r[key]["batch_ns"] for r in rounds)/calls for key in rounds[0]}
        row["median_ns"] = times
        print(n, *(f"{k} {ns/1000:.3f} us" for k, ns in times.items()), flush=True)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--cflags", required=True)
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    if sys.byteorder != "little":
        raise ValueError("the CUDA host reads little-endian words")
    os.sched_setaffinity(0, {args.cpu})
    dest = OUT / (f"radix-{args.cpu}.json" if args.bench else "radix-check.json")
    dest.unlink(missing_ok=True)
    modules = checked("Radix")
    lines = (OUT / "radix-inputs.txt").read_text().splitlines()
    params = [tuple(map(int, line.split("|"))) for line in lines]
    if [r[0] for r in params] != list(range(21)):
        raise ValueError("wrong set of input lengths")
    device = output(CUDA, "info")
    hosts = {p.name: info(p) for p in (CUDA, RUN, PROCESS)}
    cpu = Path(f"/sys/devices/system/cpu/cpu{args.cpu}/regs/identification/midr_el1")
    env = dict(start=datetime.now(UTC).isoformat(), revision=output("git", "rev-parse", "HEAD"),
               dirty=bool(output("git", "status", "--porcelain")), device=device, cpu=args.cpu,
               midr=cpu.read_text().strip() if cpu.exists() else None, linux=platform.release(),
               arch=platform.machine(), python=platform.python_version(), lean=output("lean", "--version"),
               cc=output(args.cc, "--version").splitlines()[0], cc_flags=args.cflags)
    with TemporaryDirectory(dir=OUT) as folder:
        cubin = Path(folder) / "radix.cubin"
        first = Path(folder) / "gather.cubin"
        env.update(assemble(device, cubin, PTX))
        env["gather"] = assemble(device, first, GATHER)
        image, gather = info(cubin), info(first)
        rows = [run_case(cubin, first, args.bench, *p) for p in params]
        if (modules != checked("Radix") or info(cubin) != image or info(first) != gather or
                any(info(p) != hosts[p.name] for p in (CUDA, RUN, PROCESS))):
            raise ValueError("changed image or host")
    result = dict(environment=env, modules=modules, cubin=image, gather_cubin=gather,
                  hosts=hosts, cases=rows,
                  verification=json.loads((OUT / "Radix.json").read_text())["seconds"])
    with dest.open("x") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(len(rows), "lengths,", sum(r["m"] for r in rows), "stages checked per path and compilation mode,", dest)


if __name__ == "__main__":
    main()
