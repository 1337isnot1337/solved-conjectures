"""Check the new shifted covers using exact interval, attainment and endpoint tests."""
from fractions import Fraction
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[1] / "results" / "shifted-lonely-runner-counterexamples"
covers = runpy.run_path(str(ORIGINAL / "verify.py"))["covers"]


def require(test, message):
    if not test:
        raise ValueError(message)


def check(row):
    n, speeds, nums, den = (row[key] for key in ("n", "speeds", "shift_num", "shift_den"))
    require(all(type(x) is int for x in (n, den, *speeds, *nums)), "noninteger input")
    require(len(set(speeds)) == len(speeds) == n == len(nums), "count or duplicate")
    require(min(speeds) > 0 and all(0 <= b < den for b in nums), "speed or shift")
    g, t = Fraction(row["gamma"]), Fraction(row["time"])
    require(0 < g < Fraction(1, n + 1) and 0 <= t < 1, "radius or time")

    shifts = [Fraction(b, den) for b in nums]
    require(covers(speeds, shifts, g), "closed intervals leave a gap")
    residues = [(v*t + s) % 1 for v, s in zip(speeds, shifts)]
    require(min(min(r, 1-r) for r in residues) == g, "attainment")

    # At a right endpoint t = a / m of runner v at radius 1/(n+1),
    # find a runner strictly inside its arc using integer arithmetic.
    q = n + 1
    pairs = list(zip(speeds, nums))
    for v, b in pairs:
        m = q * v * den
        for k in range(v):
            a = q * (k * den - b) + den
            for w, c in pairs:
                r = (w*a + q*v*c) % m
                if min(r, m-r) < v * den:
                    break
            else:
                raise ValueError(f"uncovered endpoint at speed {v}, lift {k}")
    print(f"n={n}, maximum {g} at {t}, {sum(speeds)} right endpoints covered")


if __name__ == "__main__":
    records = json.loads((HERE / "new-covers.json").read_text())
    require([row["n"] for row in records] == [81, 84], "unexpected runner counts")
    for record in records:
        check(record)
