# /// script
# requires-python = ">=3.12"
# ///
"""Run the frozen Fourier-Galerkin corpus with make burgers-benchmark."""
from collections import Counter
import json
from pathlib import Path
import platform
import subprocess
from time import perf_counter_ns

from check import BurgersStatus, Case, Session, unbits


def read_cases():
    for row in json.loads(Path(__file__).with_suffix(".json").read_text()):
        k, n = row["modes"], row["degree"] + 1
        v = [unbits(int(w)) for w in row["coefficients"]]
        u = [0.0] * (2 * k)
        u[3] = row["amplitude"]
        if len(v) != 2 * k * n:
            raise ValueError("bad coefficient count")
        yield row["split"], row["budget"], Case(
            "Galerkin", row["nu"], 1.0, row["horizon"], row["tolerance"], k, n,
            row["nx"], row["nt"], v, [0.0] * len(v), u)


def charge(c):
    rows = 22 * c.n + 12 * (c.n - 1) + 2 * max(0, c.n - 2)
    return 4 * c.K * c.n + 6 * c.K + rows * c.K * c.nx * c.nt


def run(cmd):
    start = perf_counter_ns()
    result = subprocess.run(cmd, capture_output=True, check=True, text=True, timeout=120)
    ms = (perf_counter_ns() - start) / 1e6
    words = [int(w) for w in result.stdout.split()]
    if len(words) != 5:
        raise ValueError(result.stdout)
    return words, ms


def main():
    output = Path("build/verified/burgers-benchmark.json")
    output.unlink(missing_ok=True)
    session = Session("build/tools/leanexe-wasmtime-host", "build/verified/burgers.wasm", 1, ".benchmark.cwasm")
    cases = list(read_cases())
    inputs = [dict(scalars=[c.nu, c.L, c.T, c.tol], dimensions=[c.K, c.n, c.nx, c.nt, budget],
                   arrays=[c.v, c.f, c.u0]) for _, budget, c in cases]
    measured = json.loads(subprocess.check_output(
        ["node", "tests/burgers/reads.mjs"], input=json.dumps(inputs), text=True, timeout=180))
    rows = []
    for i, ((split, budget, c), counts) in enumerate(zip(cases, measured, strict=True)):
        session.call(c)
        cmd = session.calls[-1]
        cost = charge(c)
        # Five command fields, then four scalars, four dimensions and the three arrays.
        guarded = cmd[:3] + ["burgersCheckBudget"] + cmd[4:13] + [f"i64:{budget}"] + cmd[13:]
        words, ms = run(guarded)
        expected = run(cmd)[0] if cost <= budget else [4, 0, 0, 0, 0]
        if words != expected:
            raise ValueError(f"case {i}: got {words}, expected {expected}")
        status = BurgersStatus(words[0])
        charged = cost if cost <= budget else 0
        if counts["status"] != status or not 0 <= counts["reads"] <= charged:
            raise ValueError(f"case {i}: expected {status.name} within {charged} reads, got {counts}")
        if status == BurgersStatus.INVALID:
            raise ValueError(f"unexpected invalid input in case {i}")
        bound = None
        if status in (BurgersStatus.CERTIFIED, BurgersStatus.ABOVE_TOLERANCE):
            bound = unbits(words[4])
            if (bound <= c.tol) != (status == BurgersStatus.CERTIFIED):
                raise ValueError(f"inconsistent tolerance in case {i}")
        row = dict(index=i, split=split, status=status.name, tolerance=c.tol, bound=bound,
                   limit=budget, required=cost, charged=charged, reads=counts["reads"], elapsedMs=ms)
        print(row)
        rows.append(row)
    counts = {}
    for split in ("published", "held-out"):
        tally = Counter(row["status"] for row in rows if row["split"] == split)
        counts[split] = {s.name: tally[s.name] for s in BurgersStatus}
        print(split, counts[split])
    report = dict(machine=platform.platform(), timing="wall time including host launch",
                  results=rows, counts=counts)
    output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
