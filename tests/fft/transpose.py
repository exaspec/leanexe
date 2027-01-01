# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check rectangular binary64 transposes on WebGPU and CUDA."""

import argparse
from contextlib import ExitStack
from datetime import UTC, datetime
from hashlib import sha256
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import re
from statistics import median
import struct
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from files import OUT, digest
from modules import GROUPS, checked
from performance.measure import info, output

CUDA = Path("build/tools/leanexe-cuda-host")
WEBGPU = Path("build/tools/leanexe-webgpu-host")
SHAPES = [(1, 1), (1, 33), (2, 16), (4, 31), (8, 13), (16, 1), (32, 64), (64, 17),
          (128, 192), (256, 256), (512, 33), (1024, 3), (4096, 2), (8192, 1)]
TIMED = [(64, 64), (64, 1024), (256, 256), (1024, 64), (1024, 1024)]
LAUNCHES = 64


def arrays(h, w):
    n = 2*h*w
    header = struct.pack("<Q", n)
    fixed = [0, 1 << 63, 1, (1 << 63) + 1, 0x7ff8000000000001, 0xfff123456789abcd,
             0x7ff0000000000000, 0xfff0000000000000, 0x7fefffffffffffff, 2**64-1]
    xs = bytearray(random.Random(81392 + (h << 32) + w).randbytes(8*n))
    for j, bits in enumerate(fixed[:n]):
        struct.pack_into("<Q", xs, 8*j, bits)
    ys = bytearray(len(xs))
    for i in range(h):
        for b in range(16):
            ys[16*i+b::16*h] = xs[16*i*w+b:16*(i+1)*w:16]
    return header + xs, header + ys


def exchange(p, commands):
    request = "\n".join(commands) + "\n"
    start = perf_counter_ns()
    p.stdin.write(request)
    p.stdin.flush()
    for command in commands:
        reply = p.stdout.readline()
        if reply != "ok\n":
            raise ValueError(f"{command}: {reply!r}")
    return perf_counter_ns() - start


def read(p, commands, name, path, expected):
    path.unlink(missing_ok=True)
    elapsed = exchange(p, [*commands, f"read {name} {path}"])
    if path.read_bytes() != expected:
        raise ValueError(f"{name}: wrong buffer contents after {len(commands)} commands")
    return elapsed


def assemble(device, path, source=GROUPS["Transpose"]["ptx"]):
    match = re.search(r"^compute capability (\d+)\.(\d+)$", device, re.MULTILINE)
    if not match:
        raise ValueError(f"missing compute capability in {device}")
    tool = Path(os.environ.get("CUDA_HOME", "/usr/local/cuda")) / "bin/ptxas"
    flags = [f"-arch=sm_{match[1]}{match[2]}", "-O3", "--fmad=false"]
    start = perf_counter_ns()
    subprocess.run([tool, *flags, source, "-o", path], check=True)
    elapsed = perf_counter_ns() - start
    return dict(version=output(tool, "--version"), flags=flags, assembly_ns=elapsed)


def devices(stack, device, images):
    sessions, details = {}, {}
    for name, path in images.items():
        web = name == "wgsl"
        if device != "both" and web != (device == "wgsl"):
            continue
        host = WEBGPU if web else CUDA
        identity = output(host, "info")
        assembly = assemble(identity, path) if name == "cubin" else {}
        image = info(path)
        command = "shader" if web else "kernel"
        start = perf_counter_ns()
        p = stack.enter_context(subprocess.Popen([host, "session"], text=True,
                                               stdin=subprocess.PIPE, stdout=subprocess.PIPE))
        exchange(p, [f"{command} t {path}"])
        elapsed = perf_counter_ns() - start
        sessions[name] = p
        details[name] = dict(info=identity, host=info(host), image=image, init_ns=elapsed, **assembly)
        print(name, identity.splitlines()[0], image["sha256"], flush=True)
    return sessions, details


def shape(root, sessions, h, w, timed):
    n = 2*h*w
    blocks = (n+63)//64
    scale = 2**28//h
    if not (h*scale == 2**28 and 0 < n < 2**29 and n <= 64*blocks and 0 < blocks <= 65535):
        raise ValueError("dispatch precondition")
    xs, ys = arrays(h, w)
    src, dst = root / "in", root / "out"
    src.write_bytes(xs)
    setup = [f"words h u64:{h}", f"words w u64:{w}", f"words s u64:{scale}",
             f"load xs {src}", f"output y {n}"]
    run = f"run t {blocks} y h w s xs"
    case = dict(height=h, width=w, words=n, blocks=blocks, input=digest(src),
                expected=sha256(ys).hexdigest(), runs=[])
    for p in sessions.values():
        read(p, [*setup, run], "y", dst, ys)
        read(p, [], "xs", dst, xs)
    if timed:
        orders = list(permutations(sessions))
        blank = struct.pack("<Q", n) + bytes(8*n)
        for order in (orders + orders[::-1]) * (6 // len(orders)):
            sample = {}
            for name in order:
                p = sessions[name]
                single = read(p, [*setup, run], "y", dst, ys)
                read(p, [f"output y {n}"], "y", dst, blank)
                batch = read(p, [run]*LAUNCHES, "y", dst, ys)
                download = read(p, [], "y", dst, ys)
                sample[name] = dict(single_ns=single, batch_ns=batch, read_ns=download)
            case["runs"].append(sample)
        for name, p in sessions.items():
            read(p, [], "xs", dst, xs)
            per_call = median(r[name]["batch_ns"] for r in case["runs"])/LAUNCHES
            single = median(r[name]["single_ns"] for r in case["runs"])
            print(h, w, name, f"single {single/1e3:.2f} us, batch {per_call/1e3:.2f} us/launch",
                  flush=True)
    return case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", choices=("ptx", "wgsl", "both"), default="both")
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    proof = checked("Transpose")
    report = OUT / f"transpose-{args.device}{'-bench' if args.bench else ''}.json"
    report.unlink(missing_ok=True)
    env = dict(start=datetime.now(UTC).isoformat(), revision=output("git", "rev-parse", "HEAD"),
               dirty=bool(output("git", "status", "--porcelain")), architecture=platform.machine(),
               linux=platform.release(), python=platform.python_version())
    with TemporaryDirectory(dir=OUT) as tmp, ExitStack() as stack:
        root = Path(tmp)
        images = {**GROUPS["Transpose"], "cubin": root / "move.cubin"}
        sessions, details = devices(stack, args.device, images)
        shapes = SHAPES + [x for x in TIMED if args.bench and x not in SHAPES]
        cases = [shape(root, sessions, h, w, args.bench and (h, w) in TIMED) for h, w in shapes]
        for name, p in sessions.items():
            tail, _ = p.communicate("quit\n")
            if p.returncode or tail or info(images[name]) != details[name]["image"]:
                raise ValueError(f"{name}: host failure, extra output, or image changed")
    if checked("Transpose") != proof:
        raise ValueError("the files changed")
    report.write_text(json.dumps(dict(environment=env, files=proof, devices=details,
                                      launches=LAUNCHES, cases=cases), indent=2) + "\n")
    print(len(cases), "shapes,", sum(c["words"] for c in cases), "words per device", report)


if __name__ == "__main__":
    main()
