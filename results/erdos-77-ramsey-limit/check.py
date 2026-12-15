"""Small exhaustive checks of the finite cover bounds. Run with Python 3.12+."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


def parameters(n, edges):
    """Return independence, clique, chromatic and cochromatic numbers."""
    pairs = list(combinations(range(n), 2))
    masks = [sum(1 << j for j, (a, b) in enumerate(pairs)
                 if (s >> a) & (s >> b) & 1) for s in range(1 << n)]
    independent = [not (edges & m) for m in masks]
    clique = [(edges & m) == m for m in masks]
    homogeneous = [a or b for a, b in zip(independent, clique)]

    def cover(allowed):
        @cache
        def opt(s):
            if not s:
                return 0
            first = s & -s
            rest = s ^ first
            t = rest
            best = s.bit_count()
            while True:
                if allowed[t | first]:
                    best = min(best, 1 + opt(rest ^ t))
                if not t:
                    return best
                t = (t - 1) & rest

        return opt((1 << n) - 1)

    def largest(allowed):
        return max(s.bit_count() for s, ok in enumerate(allowed) if ok)

    return largest(independent), largest(clique), cover(independent), cover(homogeneous)


def check(limit=5):
    totals = [Fraction(0), Fraction(0)]
    obstructions = [[], []]
    count = 0
    for n in range(1, limit + 1):
        records = [parameters(n, g) for g in range(1 << comb(n, 2))]
        count += len(records)
        h = min(max(a, w) for a, w, _, _ in records)
        p = min(a * w for a, w, _, _ in records)
        z = max(z for _, _, _, z in records)
        f = max(Fraction(c, w) for _, w, c, _ in records)
        for i, (den, value) in enumerate(((h, z), (p, f))):
            u = Fraction(1, den)
            previous = totals[i]
            totals[i] += u
            v = totals[i] / n
            assert u <= Fraction(value, n) <= v
            if n > 1:
                assert v - u == (n - 1) * (previous / (n - 1) - v)
            obstructions[i].append(den)
        print(f"n={n}  min max={h}  min product={p}  Z={z}  f={f}")

    for i, denoms in enumerate(obstructions):
        d = i + 1
        capped = [max(n for n, den in enumerate(denoms, 1) if den <= k**d)
                  for k in range(1, limit + 1)]
        for n, den in enumerate(denoms, 1):
            j = min(k for k in range(1, limit + 1) if k**d >= den)
            # Beyond the last threshold all indicators are one.
            series = sum(Fraction(1, k * (k + 1))
                         for k, threshold in enumerate(capped, 1) if n <= threshold)
            assert series + Fraction(1, limit + 1) == Fraction(1, j)
    print(f"Checked {count} labelled graphs and both inverse formulas.")


if __name__ == "__main__":
    check()
