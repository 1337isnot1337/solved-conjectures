"""Exact examples for the minimizer theorem. The general recursion is proved in the text."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[1] / "results" / "shifted-lonely-runner-counterexamples"
gamma_exact = runpy.run_path(str(ORIGINAL / "verify.py"))["gamma_exact"]


def require(ok, data):
    if not ok:
        raise ValueError(data)


def check_pairs():
    # Compare the distance-to-fiber formula with the original all-time verifier.
    half = F(1, 2)
    count = 0
    for b in range(2, 12):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for j in range(12):
                for k in (0, 1, 5):
                    s, t = F(j, 12), F(k, 12)
                    d = (b * s - a * t - (b - a) * half) % 1
                    expected = half - min(d, 1 - d) / (a + b)
                    got = gamma_exact([a, b], [s, t])
                    require(got == expected, (a, b, s, t, got, expected))
                    if (a, b) == (1, 2):
                        require((got == F(1, 3)) == ((2 * s - t) % 1 == 0), (s, t))
                    count += 1
    return count


def check_contacts():
    # Project the first two rows of the three-row example onto x_1.
    # Here s = (0, delta, 0) and x_2 can range over [1/3,2/3].
    r = F(1, 3)
    for delta in (F(0), F(1, 60), F(-1, 60)):
        pieces = {}
        for m in range(-1, 3):
            lo = max(r, (m + r - delta) / 2)
            hi = min(1 - r, (m + 1 - r - delta) / 2)
            if lo <= hi:
                pieces[m] = (lo, hi)
        if delta == 0:
            expected = {0: (r, r), 1: (2 * r, 2 * r)}
        elif delta > 0:
            expected = {1: (2 * r - delta / 2, 2 * r)}
        else:
            expected = {0: (r, r - delta / 2)}
        require(pieces == expected, (delta, pieces))


def check_improvements():
    for q in range(1, 49):
        v = [1, 2, 3 * q]
        g = gamma_exact(v, [F(0)] * 3)
        require(g == F(q, 3 * q + 1) < F(1, 3), (v, g))


if __name__ == "__main__":
    pairs = check_pairs()
    check_contacts()
    check_improvements()
    print(f"Checked {pairs} shifted pairs, 3 contact lists and 48 strict improvements.")
