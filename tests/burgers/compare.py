# /// script
# requires-python = ">=3.12"
# ///
"""Explore two independent changes on the frozen corpus. Run make burgers-compare.

These diagnostics do not issue certificates. They compare against the exact words returned by
the Wasm baseline. All inputs have period 1, a zero source and a dyadic time step.
"""
from fractions import Fraction as F
import json
import math
from pathlib import Path
import subprocess
from time import perf_counter

from benchmark import charge, read_cases
from check import bits, unbits


def shift_row(row, start):
    """Exact translation p(start+s) in ascending powers of s."""
    return [sum(F(row[j]) * math.comb(j, i) * start ** (j - i) for j in range(i, len(row)))
            for i in range(len(row))]


def up(x):
    nearest = float(x)
    return math.nextafter(nearest, math.inf) if F(nearest) < x else nearest


def local_rows(c):
    dt = F(c.T) / c.nt
    previous = [F(c.v[i]) for i in range(0, len(c.v), c.n)]
    for j in range(c.nt):
        jump, displacement = F(0), F(0)
        local = []
        for i in range(2 * c.K):
            exact = shift_row(c.v[i * c.n:(i + 1) * c.n], j * dt)
            rounded = [float(a) for a in exact]
            # |sin| and |cos| are at most one. On a unit period, the sum of the absolute
            # coefficient errors times dt^k also bounds their spatial L² norm.
            jump += abs(previous[i] - F(rounded[0]))
            displacement += sum(abs(a - F(b)) * dt**k
                                for k, (a, b) in enumerate(zip(exact, rounded, strict=True)))
            previous[i] = sum(F(b) * dt**k for k, b in enumerate(rounded))
            local.extend(rounded)
        yield [up(jump), up(displacement)], local


def payload(c, limit):
    if c.L != 1 or any(c.f):
        raise ValueError("experiment requires unit length and zero forcing")
    lines = [[bits(c.nu), bits(c.T), c.K, c.n, c.nx, c.nt, limit], map(bits, c.v), map(bits, c.u0)]
    for correction, local in local_rows(c):
        lines.extend([map(bits, correction), map(bits, local)])
    return "".join(" ".join(map(str, line)) + "\n" for line in lines)


def main():
    directory = Path("build/verified")
    output = directory / "burgers-comparison.json"
    output.unlink(missing_ok=True)
    baseline = json.loads((directory / "burgers-benchmark.json").read_text())["results"]
    rows = []
    for i, ((split, limit, c), expected) in enumerate(zip(read_cases(), baseline, strict=True)):
        cost = charge(c)
        # Per row and slab allow triangular translation, conversion, two passes over pairs
        # of coefficients, evaluation of the old endpoint, and both sides of a join.
        shifted_cost = cost + 2 * c.K * c.nt * (c.n * (c.n + 1) // 2 + 6 * c.n + 2)
        row = dict(index=i, split=split, tolerance=c.tol, limit=limit, baselineCost=cost,
                   shiftedCost=shifted_cost)
        if cost > limit:
            if expected["status"] != "OVER_BUDGET":
                raise ValueError("expected refusal")
            row["skipped"] = "over budget"
        else:
            if shifted_cost > limit:
                raise ValueError("time shift exceeds frozen budget")
            start = perf_counter()
            result = subprocess.run([".lake/build/bin/burgers-compare"], input=payload(c, limit),
                                    text=True, capture_output=True, check=True, timeout=120)
            base, spatial, shifted = [unbits(int(x)) for x in result.stdout.split()]
            if base != expected["bound"]:
                raise ValueError(f"case {i}: Lean and Wasm baselines differ")
            row.update(baseline=base, spatial=spatial, shifted=shifted,
                       totalExperimentMs=1000 * (perf_counter() - start))
        rows.append(row)
        print(row)
    counts = {field: sum(row[field] <= row["tolerance"] for row in rows
                         if field in row and row["split"] == "held-out")
              for field in ["baseline", "spatial", "shifted"]}
    print("Held-out results at tolerance (experimental only)", counts)
    output.write_text(json.dumps(dict(results=rows, heldOut=counts), indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
