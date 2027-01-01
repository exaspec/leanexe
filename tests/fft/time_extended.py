# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Time the optional FFT files, including sessions that retain the plan."""

import argparse
from itertools import permutations
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from files import FILES, OUT, digest
from modules import GROUPS, PROGRAMS, checked
from performance.measure import HOST, OUT as PERF, environment, output, process_stats, timed
from time_fft import check_artifacts, workloads

DATA = OUT / "extended"
MODULES = {key: GROUPS[key][key.lower()] for key in PROGRAMS} | {"O3": FILES["o3"]}
NAMES = {"fft": ("grouped", "planned"), "ifft": ("unGrouped", "unPlanned")}


def files():
    check_artifacts()
    return {key: checked(key)[key.lower()] for key in PROGRAMS} | {"O3": digest(FILES["o3"])}


def data(key, words):
    path = DATA / f"{key}.bin"
    if path.stat().st_size != words*8:
        raise ValueError(f"{key} has the wrong length")
    return path


def request(group, export, calls, cost, expected, *args):
    limit = 4288 + (calls+1)*cost
    if calls < 1 or limit > 65536*65535:
        raise ValueError((export, calls, limit))
    return dict(module=group, export=export, calls=calls, heap_limit=limit,
                expected=str(expected), args=[str(v) if isinstance(v, Path) else v for v in args])


def power(n, base):
    plan = data(f"plan-{n}", 2*n)
    calls = base[f"fft-{n}"]["calls"]
    cost = 80*n + 280
    yield f"prepare-{n}", [request("Plans", "prepare", calls, cost, plan, n)]
    for name, (group, use) in NAMES.items():
        calls = base[f"{name}-{n}"]["calls"]
        x, y = OUT / f"input-{n}.bin", OUT / f"{name}-{n}.bin"
        yield f"{name}-{n}", [
            request("O3", name, calls, 72*n+280, y, x),
            request("Plans", group, calls, cost, y, x),
            request("Plans", use, calls, cost, y, plan, x)]
        if name == "fft":
            x, y = data(f"padded-{n}", 2*n), data(f"spectrum-{n}", 2*n)
            special = request("Real", "real", calls, 72*(n//2)+296,
                              data(f"half-{n}", n+2), data(f"real-{n}", n))
        else:
            x, y = data(f"reflected-{n}", 2*n), data(f"complex-{n}", 2*n)
            special = request("Real", "inverseReal", calls, 88*(n//2)+352,
                              data(f"samples-{n}", n), data(f"half-{n}", n+2))
        yield f"real-{name}-{n}", [
            request("O3", name, calls, 72*n+280, y, x),
            request("Plans", group, calls, cost, y, x), special]


def rectangle(a, b):
    if min(a, b) < 0 or max(a, b) > 28:
        raise ValueError((a, b))
    n = 1 << (a+b)
    cost = 80*n + 40*((1 << a)+(1 << b)) + 616
    key = f"{a}-{b}"
    x, y, z = [data(f"{k}-{key}", 2*n) for k in ("matrix", "forward", "backward")]
    yield f"rectangle-{key}", [
        request("Rectangle", name, max(2, 8192//n), cost, dst, src, a, b)
        for name, src, dst in [("rectangle", x, y), ("rowsCols", x, y), ("undoRows", y, z)]]


def general(a, b):
    n = a*b
    if a < 1 or b < 1 or b & (b-1) or n > 2**27:
        raise ValueError((a, b))
    size = 1 << (2*n-2).bit_length()
    key = f"{a}-{b}"
    x = data(f"data-{key}", 2*n)
    for act, blue, mixed in [("fft", "fastTransform", "fastMixed"),
                              ("ifft", "fastInverse", "inverseMixed")]:
        yield f"general-{act}-{key}", [
            request("General", blue, max(2, min(2048, 16384//size)), 184*size+32*n+840,
                    data(f"{blue}-{key}", 2*n), x),
            request("General", mixed, max(1, min(2048, 98304//(n*(a+3)))), 80*n+40*b+448,
                    data(f"{mixed}-{key}", 2*n), x, a, b)]


def cases():
    base = workloads()
    rows = {}
    for line in (DATA / "shapes.txt").read_text().splitlines():
        kind, left, right = line.split("|")
        a, b = int(left), int(right)
        if kind == "plans" and 1 <= a < 28 and b == 0:
            group = power(1 << a, base)
        elif kind == "rectangle":
            group = rectangle(a, b)
        elif kind == "general":
            group = general(a, b)
        else:
            raise ValueError(line)
        for key, calls in group:
            if key in rows:
                raise ValueError(f"duplicate shape {key}")
            rows[key] = {call["export"]: call for call in calls}
    if len(rows) != 70 or not base.keys() <= rows.keys():
        raise ValueError("incomplete set of FFT cases")
    return rows


def hashes(rows):
    return {v: digest(Path(v)) for group in rows.values() for call in group.values()
            for v in [call["expected"], *call["args"]] if isinstance(v, str)}


def run(modules, call, result, count=False):
    wasm = modules[call["module"]]
    args = [call["export"], f"file-u64:{result}",
            *(f"i64:{v}" if isinstance(v, int) else f"file-u64:{v}" for v in call["args"])]
    if count:
        tag, a, r = output(HOST, "call-stats", wasm, *args).split()
        if tag != "stats":
            raise ValueError(f"no counters for {call}")
        record = dict(allocations=int(a), releases=int(r))
    else:
        n = call["calls"]
        record = timed([HOST, "bench", wasm, "60", str(n), *args], "", n, True)
    if result.read_bytes() != Path(call["expected"]).read_bytes():
        raise ValueError(f"result differs from Lean for {call}")
    result.unlink()
    return record


def session_script(call, n, held, result):
    commands = [f"arg-u64 {n}", "call prepare 1", "keep 0 result:0"] if held else []
    for _ in range(call["calls"]+1):
        if len(call["args"]) == 2 and not held:
            commands.append(f"file-u64 0 {call['args'][0]}")
        commands.append(f"file-u64 1 {call['args'][-1]}")
        if len(call["args"]) == 2:
            commands.append("arg-ptr 0")
        commands.extend(["arg-ptr 1", f"call {call['export']} 1"])
    commands.extend([f"save-u64 result:0 {result}", "stats", "memory-size", "done"])
    return "\n".join(commands) + "\n"


def session(modules, call, script, n, held, result):
    wasm = modules[call["module"]]
    with script.open("rb") as f:
        lines = subprocess.check_output([PERF / "process", HOST, "session", wasm],
                                        stdin=f, text=True).splitlines()
    *calls, saved, stats, memory, elapsed = lines
    count = call["calls"]+1
    if (len(calls) != count + held or saved != f"saved {2*n}" or
            any(x.split()[0] != "results" or int(x.split()[1]) == 0 for x in calls) or
            result.read_bytes() != Path(call["expected"]).read_bytes()):
        raise ValueError(f"session disagrees with Lean for {call}")
    result.unlink()
    inverse = call["export"] in ("ifft", "unGrouped", "unPlanned")
    allocations = count*(4+inverse-held) + held
    releases = count*(2+inverse-(len(call["args"]) == 2))
    tag, size = memory.split()
    limit = call["heap_limit"]
    if (stats != f"stats {allocations} {releases}" or tag != "memory-size" or
            int(size) > max(16, (limit+65535)//65536)*65536):
        raise ValueError((stats, memory, call))
    return dict(**process_stats(elapsed), allocations=allocations, releases=releases, memory=int(size))


def sessions(modules, name, n, calls, result):
    grouped, planned = NAMES[name]
    limit = 4288 + 16*n + 56 + (calls[planned]["calls"]+1)*(64*n+224)
    if n >= 2**28 or limit > 65536*65535:
        raise ValueError((name, n, limit))
    modes = dict(O3=calls[name], grouped=calls[grouped], reload=calls[planned],
                 held=calls[planned] | dict(heap_limit=limit))
    for key, call in modes.items():
        script = session_script(call, n, key == "held", result)
        (result.parent / key).write_text(script)
    runs = [{k: session(modules, modes[k], result.parent / k, n, k == "held", result)
             for k in order} for order in permutations(modes)]
    return dict(modes=modes, runs=runs,
                median_ns={k: median(row[k]["process_ns"] for row in runs) for k in modes})


def measure(modules, calls, result):
    stats = {k: run(modules, call, result, True) for k, call in calls.items()}
    orders = list(permutations(calls))
    runs = [{k: run(modules, calls[k], result) for k in order}
            for order in orders * (24//len(orders))]
    medians = {k: median(row[k]["batch_ns"] for row in runs)/call["calls"]
               for k, call in calls.items()}
    return dict(requests=calls, stats=stats, runs=runs, median_ns=medians)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasmtime", type=Path)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = parser.parse_args()
    args.level, args.native = "fft-extended", False
    os.sched_setaffinity(0, {args.cpu})
    report = OUT / f"extended-{args.cpu}.json"
    report.unlink(missing_ok=True)
    env = environment(args.cpu, args)
    sources = files()
    rows = cases()
    inputs = hashes(rows)
    timings, held = {}, {}
    with TemporaryDirectory(dir=OUT) as tmp:
        result = Path(tmp) / "result.bin"
        modules = {k: Path(tmp) / f"{k}.cwasm" for k in MODULES}
        for k, wasm in modules.items():
            output(HOST, "compile", MODULES[k], wasm)
        for key, calls in rows.items():
            timings[key] = measure(modules, calls, result)
            name, length = key.split("-", 1)
            if name in NAMES and int(length) in (64, 1024, 4096, 65536):
                held[key] = sessions(modules, name, int(length), calls, result)
            values = timings[key]["median_ns"]
            print(key, *(f"{k} {v/1000:.3f} us" for k, v in values.items()), flush=True)
    if rows != cases() or inputs != hashes(rows) or sources != files():
        raise ValueError("an FFT file or workload changed during measurement")
    report.write_text(json.dumps(dict(environment=env, modules=sources, inputs=inputs,
                                      cases=timings, sessions=held), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    main()
