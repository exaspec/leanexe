# /// script
# requires-python = ">=3.12"
# ///
"""The host program of the binary32 channel contraction on contiguous binary32 tensors: the
conversion in native Lean, in the WebAssembly module liblinalgchannel32host, and in Python, and
the session lines run on the GPU through build/tools/leanexe-cuda-host.

`corpus DIR` writes a deterministic corpus: for each case, four files of contiguous binary32
tensors, W, b, lo, and hi, as 4-byte little-endian values with no padding, the bytes that an
array of float32 holds, and DIR/manifest.txt, which lists the files and the dimensions m, n, s for
tests/linalgchannel32host/Lines.lean.  The cases are layers of up to 64 by 64 on up to 64 boxes,
odd element counts, empty dimensions, NaN payloads, infinities, signed zeros, subnormals,
magnitudes beyond 2^50, tensors one element short and one element long, among them two in the
same number of words as the right length, ends of different lengths, and dimensions at and past
the limits of check32.

`check DIR CUDAHOST CUBIN WASMHOST HOSTMODULE MODULE32` reads DIR/lines.txt, which Lines.lean
wrote, and requires for every case: rejected exactly when ShapeFits fails, evaluated in Python on
the tensors' byte counts and words; for an accepted case, words lines whose buffers hold each
tensor's element count followed by its elements' bits, which Python decodes from the bytes with
struct and in which every NaN pattern becomes 0x7FC00000; the dimensions, the output of m s
elements, and a launch of (m s + 63) / 64 blocks with the output after the parameters W b lo hi m n
s t; check32 and unpack32 of the WebAssembly module on the same words with the same verdict and
elements; and, in one session of the CUDA host that loads the kernel from CUBIN, the output words
of the lines equal to the words that native Lean computes, which also equal those of chanAffine32
of the module liblinalgchannel32 on the unpacked arrays.  It prints the counts and the time of
the conversion of the largest tensor in Wasmtime's bench mode.
Usage: uv run tests/linalgchannel32host/check.py corpus DIR, or
uv run tests/linalgchannel32host/check.py check DIR CUDAHOST CUBIN WASMHOST HOSTMODULE MODULE32.
Fails on any differing word or verdict."""
import math
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

CANONICAL_NAN = 0x7FC00000


def bits32(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def is_nan(w: int) -> bool:
    return (w & 0x7F800000) == 0x7F800000 and (w & 0x007FFFFF) != 0


def tensor_bytes(bits) -> bytes:
    return struct.pack(f"<{len(bits)}I", *bits)


def packed_words(data: bytes):
    """The bytes as little-endian words, the last partial word filled with zeros."""
    data = data + bytes(-len(data) % 8)
    return list(struct.unpack(f"<{len(data) // 8}Q", data))


def corpus():
    """Cases (name, W bits, b bits, lo bits, hi bits, m, n, s)."""
    rng = random.Random(20261208)

    def value(scale=4.0):
        return bits32(rng.uniform(-scale, scale))

    def layer(m, n, s, name):
        W = [value() for _ in range(m * n)]
        b = [value() for _ in range(m)]
        lo, hi = [], []
        for _ in range(s * n):
            c, r = rng.uniform(-4, 4), abs(rng.uniform(0, 0.5))
            lo.append(bits32(c - r))
            hi.append(bits32(c + r))
        return [name, W, b, lo, hi, m, n, s]

    out = [layer(1, 1, 1, "1 by 1 on 1 box"), layer(16, 16, 64, "16 by 16 on 64 boxes"),
           layer(64, 64, 64, "64 by 64 on 64 boxes"),
           layer(3, 5, 7, "odd counts, 3 by 5 on 7 boxes"),
           layer(0, 4, 3, "no rows"), layer(2, 0, 3, "no columns"), layer(2, 3, 0, "no boxes")]
    special = layer(4, 3, 5, "special values")
    special[1][0] = 0x7FC12345
    special[1][4] = 0xFFC00001
    special[3][2] = 0xFF800000
    special[4][7] = 0x80000000
    special[3][8] = 0x00000001
    special[4][8] = 0x00000001
    special[1][6] = bits32(2.0 ** 51)
    special[3][11] = 0x7F800001
    out.append(special)
    short = layer(3, 5, 2, "W one element short")
    short[1] = short[1][:-1]
    out.append(short)
    padded = layer(2, 3, 4, "lo one element short of an even count, in the same words")
    padded[3] = padded[3][:-1]
    out.append(padded)
    long = layer(3, 5, 2, "W one element long, in the same words")
    long[1] = long[1] + [bits32(7.0)]
    out.append(long)
    longer = layer(2, 2, 2, "b one word long")
    longer[2] = longer[2] + [bits32(1.0), bits32(2.0)]
    out.append(longer)
    differ = layer(2, 3, 4, "lo and hi of different lengths")
    differ[4] = differ[4][:-2]
    out.append(differ)
    out.append(["n at 2^32 with no rows or boxes", [], [], [], [], 0, 2 ** 32, 0])
    out.append(["n below 2^32 with no rows or boxes", [], [], [], [], 0, 2 ** 32 - 1, 0])
    out.append(["m at 2^29", [], [0] * 2, [], [], 2 ** 29, 0, 0])
    out.append(["s at 2^32", [], [], [], [], 0, 0, 2 ** 32])
    out.append(["m s at 2^29", [], [0], [], [], 1, 0, 2 ** 29])
    out.append(["m n s past 2^64", [], [], [], [], 2 ** 28, 2 ** 31, 2 ** 31])
    return out


def shape_fits(Wb, bb, lob, hib, m, n, s):
    """ShapeFits with each tensor's byte count and its packed words."""
    data = (Wb, bb, lob, hib)
    counts = (m * n, m, s * n, s * n)
    return (m < 2 ** 29 and n < 2 ** 32 and s < 2 ** 32 and m * n < 2 ** 29 and s * n < 2 ** 29
            and m * s < 2 ** 29 and all(len(d) == 4 * c for d, c in zip(data, counts))
            and all(len(packed_words(d)) == (len(d) + 7) // 8 for d in data))


def expected_buffer(data: bytes, c: int):
    """The kernel's buffer of the first c elements of a tensor's bytes, decoded with struct, a
    NaN pattern as the canonical NaN and an element past the bytes as 0."""
    padded = data + bytes(max(0, 4 * c - len(data)))
    elems = list(struct.unpack(f"<{c}I", padded[:4 * c]))
    return [c] + [CANONICAL_NAN if is_nan(w) else w for w in elems]


def write_corpus(directory: Path):
    directory.mkdir(parents=True, exist_ok=True)
    rows = []
    for k, (name, *tensors, m, n, s) in enumerate(corpus()):
        paths = []
        for label, bits in zip(("W", "b", "lo", "hi"), tensors):
            p = directory / f"c{k}_{label}.bin"
            p.write_bytes(tensor_bytes(bits))
            paths.append(str(p))
        rows.append(" ".join(paths + [str(m), str(n), str(s)]))
    (directory / "manifest.txt").write_text("\n".join(rows) + "\n")
    print(f"wrote {len(rows)} cases to {directory}")


def blocks_of(lines):
    cases, current = [], []
    for line in lines:
        if line == "end":
            cases.append(current)
            current = []
        else:
            current.append(line)
    return cases


def wasm_call(host, module, export, kind, args):
    out = subprocess.run([host, "call", module, export, kind, *args], capture_output=True,
                         text=True, check=True).stdout
    return [int(w) for w in out.replace("[", " ").replace("]", " ").replace(",", " ").split()]


def check(directory: Path, cuda, cubin, wasm, hostmodule, module32):
    failures = []
    cases = corpus()
    blocks = blocks_of((directory / "lines.txt").read_text().splitlines())
    if len(blocks) != len(cases):
        raise SystemExit(f"{len(blocks)} blocks of lines for {len(cases)} cases")
    work = Path(tempfile.mkdtemp())
    accepted = rejected = 0
    gpu_cases = []
    for k, ((name, *tensors, m, n, s), block) in enumerate(zip(cases, blocks)):
        data = [(directory / f"c{k}_{label}.bin").read_bytes() for label in ("W", "b", "lo", "hi")]
        fits = shape_fits(*data, m, n, s)
        word_files = []
        for label, d in zip(("W", "b", "lo", "hi"), data):
            p = work / f"c{k}_{label}.u64"
            words = packed_words(d)
            p.write_bytes(struct.pack(f"<{len(words)}Q", *words))
            word_files.append(p)
        args = []
        for p, d in zip(word_files, data):
            args += [f"file-u64:{p}", f"i64:{len(d)}"]
        verdict = wasm_call(wasm, hostmodule, "check32", "i64",
                            args + [f"i64:{m}", f"i64:{n}", f"i64:{s}"])
        if verdict != [1 if fits else 0]:
            failures.append(f"{name}: check32 in Wasmtime gives {verdict}, ShapeFits {fits}")
        if block == ["rejected"]:
            rejected += 1
            if fits:
                failures.append(f"{name}: rejected, but the shape fits")
            continue
        accepted += 1
        if not fits:
            failures.append(f"{name}: accepted, but the shape does not fit")
            continue
        t = m * s
        counts = (m * n, m, s * n, s * n)
        lines = block[:-1]
        expect = [int(w) for w in block[-1].split()[1:]]
        want = [f"words {label} u64:{','.join(map(str, expected_buffer(d, c)))}"
                for label, d, c in zip(("W", "b", "lo", "hi"), data, counts)]
        want += [f"words m u64:{m}", f"words n u64:{n}", f"words s u64:{s}", f"words t u64:{t}",
                 f"output out {t}", f"run k {(t + 63) // 64} out W b lo hi m n s t"]
        if lines != want:
            failures.append(f"{name}: the session lines differ from the decoded tensors")
        for label, p, c, d in zip(("W", "b", "lo", "hi"), word_files, counts, data):
            got = wasm_call(wasm, hostmodule, "unpack32", "array-u64",
                            [f"file-u64:{p}", f"i64:{c}"])
            if got != expected_buffer(d, c)[1:]:
                failures.append(f"{name}: unpack32 of {label} in Wasmtime differs")
        unpacked = [expected_buffer(d, c)[1:] for d, c in zip(data, counts)]
        files32 = []
        for label, xs in zip(("W", "b", "lo", "hi"), unpacked):
            p = work / f"c{k}_{label}.f32"
            p.write_bytes(struct.pack(f"<{len(xs)}Q", *xs))
            files32.append(p)
        cpu = wasm_call(wasm, module32, "chanAffine32", "array-u64",
                        [f"file-u64:{p}" for p in files32] +
                        [f"i64:{m}", f"i64:{n}", f"i64:{s}", f"i64:{t}"])
        if cpu != expect:
            failures.append(f"{name}: chanAffine32 in Wasmtime differs from native Lean")
        gpu_cases.append((name, lines, expect))

    proc = subprocess.Popen([cuda, "session"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            text=True)

    def send(line):
        proc.stdin.write(line + "\n")
        proc.stdin.flush()
        reply = proc.stdout.readline().strip()
        if reply != "ok":
            raise SystemExit(f"session: {line[:80]}: {reply}")

    send(f"kernel k {cubin}")
    gpu_words = 0
    for j, (name, lines, expect) in enumerate(gpu_cases):
        for line in lines:
            send(line)
        out = work / f"out{j}.bin"
        send(f"read out {out}")
        raw = out.read_bytes()
        got = list(struct.unpack(f"<{len(raw) // 8}Q", raw))
        if got != [len(expect)] + expect:
            failures.append(f"{name}: the GPU's output differs from native Lean")
        gpu_words += len(expect)
    proc.stdin.write("quit\n")
    proc.stdin.close()
    if proc.wait() != 0:
        raise SystemExit("session: the host failed")

    print(f"{len(cases)} cases: {accepted} accepted and {rejected} rejected by the host program, "
          "each as the evaluation of ShapeFits in Python and check32 in Wasmtime give")
    print(f"session lines of the accepted cases hold the tensors' elements as struct decodes them, "
          f"and unpack32 in Wasmtime gives the same words; {gpu_words} output words from the GPU "
          f"equal native Lean's and those of chanAffine32 in Wasmtime")
    name, *tensors, m, n, s = cases[2]
    p = work / "c2_W.u64"
    bench = subprocess.run([wasm, "bench", hostmodule, "1", "100000", "unpack32", "array-u64",
                            f"file-u64:{p}", f"i64:{m * n}"], capture_output=True, text=True,
                           check=True)
    line = [x for x in (bench.stdout + bench.stderr).splitlines() if x.startswith("bench ")][0]
    count, total = (int(x) for x in line.split()[1:])
    print(f"unpack32 of {m * n} elements in Wasmtime's bench mode: {total / count / 1e3:.2f} us "
          f"per call ({count} calls)")
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


def main():
    if sys.argv[1:2] == ["corpus"] and len(sys.argv) == 3:
        write_corpus(Path(sys.argv[2]))
    elif sys.argv[1:2] == ["check"] and len(sys.argv) == 8:
        check(Path(sys.argv[2]), *sys.argv[3:8])
    else:
        raise SystemExit(__doc__)


main()
