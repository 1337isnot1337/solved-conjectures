"""Finite cross-checks for the square perturbation proof. Standard library only."""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt


def differences(xs, ys, mod):
    return Counter(mod(x - y) for x in xs for y in ys)


def check_table(rows, columns, mod):
    cells = defaultdict(list)
    for u, v in product(rows, columns):
        cells[mod(u + v)].append((u, v))
    k = len(cells)
    checked = positive = 0
    for choices in product(*([None, *pairs] for pairs in cells.values())):
        edges = [e for e in choices if e is not None]
        sums = {mod(u + v) for u, v in edges}
        assert len(edges) == len(sums)
        diffs = differences(sums, sums, mod)
        diffs.pop(0, None)
        d = max(diffs.values(), default=1)
        j = differences(sums, cells, mod)
        assert sum(n * n for n in j.values()) <= k * len(sums) + k * (k - 1) * d

        # Count the two factors in the row and column Cauchy bounds.
        for i, side, opposite in [(0, rows, columns), (1, columns, rows)]:
            degrees = Counter(edge[i] for edge in edges)
            translated = Counter(mod(edge[i] - y) for edge in edges for y in side)
            assert all(n <= j[t] for t, n in translated.items())
            assert sum(n * (n - 1) for n in degrees.values()) <= (
                d * len(opposite) * (len(opposite) - 1)
            )

        excess = max(0, len(sums) - len(rows) - len(columns))
        positive += excess > 0
        assert excess**10 <= 4**10 * d**5 * k**9
        checked += 1
    return checked, positive


def check_rounding():
    # Use all decompositions in the interval, including both possible carries.
    for h in range(1, 13):
        roots = range(2 * h + 1, 2 * h + 41)
        choices = {}
        for n in roots:
            q = n * n
            values = {a // h + (q - a) // h for a in range(q + 1)}
            assert values <= {q // h, q // h - 1}
            assert all(0 <= q - h * s < 2 * h for s in values)
            for s in values:
                assert s not in choices
                choices[s] = q
        for s, t in product(choices, repeat=2):
            if s != t and choices[s] != choices[t]:
                assert abs(choices[s] - choices[t] - h * (s - t)) < 2 * h
        # Include cells meeting an interval at its closed endpoints.
        for x in range(4 * h):
            assert len({a // h for a in range(x, x + h + 1)}) <= 2

    q = {n * n for n in range(101)}
    shifted = {n + 1 for n in q}
    assert q & shifted == {1}
    for x in range(1, 10001):
        # Exactly the squares through x-1, with the duplicate 1 removed.
        assert sum(y <= x for y in shifted - q) == isqrt(x - 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    cases = [
        (range(4), range(4), lambda x: x),
        ((0, 1, 4), (0, 2, 6, 11), lambda x: x),
        (range(4), range(4), lambda x: x % 4),
    ]
    totals = [check_table(*case) for case in cases]
    print(f"{sum(n for n, _ in totals)} selections, "
          f"{sum(p for _, p in totals)} with positive excess")
    check_rounding()
    print("Rounding for H=1..12 and sharpness through 10000 passed.")
