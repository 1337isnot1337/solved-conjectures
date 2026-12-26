#!/usr/bin/env python3
"""Direct finite checks for the half-cell range theorem in Erdős #36."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_four_shift_condition import exchanged, subdivide
from check_plateau_exchanges import correlate_heights, require


def jump_data(a):
    length = len(a)
    steps = [y - x for x, y in pairwise(a)]
    c = dict(enumerate(correlate_heights(a, 1), 1 - length))
    peak = max(c.values())
    t, d = {}, {}
    for k in range(-length, length + 1):
        j = abs(k)
        t[k] = sum(x * y for x, y in zip(steps, steps[j:]))
        d[k] = 2 * c.get(k, 0) - c.get(k - 1, 0) - c.get(k + 1, 0)
    # At the two outer lags the full jump product is exterior at both ends.
    d[-length] = d[length] = 0
    return c, peak, t, d


def classify(c, peak, t, d):
    active = {k for k, value in c.items() if value == peak}
    edges = [k for k in active if k + 1 in active]
    interior = [t[k] for k in active if d[k] == 0]
    if any(t[k] + t[k + 1] >= 0 for k in edges):
        return None
    if interior and min(interior) <= 0 <= max(interior):
        return None
    if interior and max(interior) > 0:
        return "positive"
    cutoff = Fraction(0)
    for k in edges:
        cutoff = max(cutoff, Fraction(1, 4))
        for left, right in ((k, k + 1), (k + 1, k)):
            if t[left] == 0:
                cutoff = max(cutoff, Fraction(1, 3))
            if t[left] > 0:
                require(
                    t[left] == 1 and d[left] == 1 and t[right] <= -2, "endpoint jump"
                )
                cutoff = max(
                    cutoff, Fraction(2, 5) if t[right] == -2 else Fraction(3, 8)
                )
    return cutoff


def direct(a, peak, q, den, terms):
    red = exchanged(subdivide(a, q), den, terms)
    values = correlate_heights(red, den)
    return max(values) < q * den**2 * peak, values


def check_identity(a, data, q, den, terms):
    """Compare every refined lag, including the two partial overlaps at the ends."""
    c, m, t, d = data
    _, values = direct(a, m, q, den, terms)
    tail = [sum(p for s, p in terms if s > i) for i in range(q)]
    z = [sum(tail[h:]) for h in range(q + 1)]
    mid = []
    for h in range(q + 1):
        same = sum(x * y for x, y in zip(tail, tail[h:]))
        crossed = sum(x * y for x, y in zip(tail, reversed(tail[:h])))
        mid.append(den * z[h] - 2 * same + crossed)
    for lag, exact in enumerate(values, 1 - q * len(a)):
        k, h = divmod(lag, q)
        base = (q - h) * c.get(k, 0) + h * c.get(k + 1, 0)
        pred = base * den**2
        for j, u in ((k, h), (k + 1, q - h)):
            pred += t[j] * mid[u] - den * d[j] * z[u]
        require(pred == exact, f"strip formula at {lag}/{q}")


def words(n):
    for red in combinations(range(1, 2 * n), n - 1):
        yield [1] + [int(i in red) for i in range(1, 2 * n)]


def endpoint_example(word):
    a = list(map(int, word))
    c, peak, t, d = jump_data(a)
    active = sorted(k for k in c if c[k] == peak)
    covered = set()
    for k in active:
        for i, bit in enumerate(a):
            if bit and 0 <= i + k < len(a) and not a[i + k]:
                covered.update((i, i + k))
    require(len(covered) == len(a), "missing endpoint")
    cutoff = classify(c, peak, t, d)
    print(word, "peak", peak, "contacts", active, "range test", cutoff)
    for p in (7, 8, 9):
        ok, vals = direct(a, peak, 2, 16, [(1, p)])
        if ok:
            print("  weight", Fraction(p, 16), "new peak", Fraction(max(vals), 512))


def seven_contacts():
    a = list(map(int, "110000001001101111110101101000"))
    endpoint_example("".join(map(str, a)))
    c, peak, t, _d = jump_data(a)
    active = sorted(k for k in c if c[k] == peak)
    require(
        peak == 7 and active == [*range(-14, -7), -6, 1, 2, 4, 5, 6], "seven contacts"
    )
    require([t[k] for k in active if k > 0] == [-7, 0, -2, 1, -3], "one-sided test")
    ok, vals = direct(a, peak, 2, 288, [(1, 97), (2, 16), (3, 16), (4, 16)])
    where = [i for i, v in enumerate(vals, 1 - 2 * len(a)) if v == max(vals)]
    result = Fraction(max(vals), 2 * 288**2)
    require(ok and result == Fraction(565, 81) and where == [-22], "long range")
    print("peak", result, "at fine lag", where)


def main():
    seven_contacts()
    hist = Counter()
    runs = Counter()
    identity = 0
    trial = {
        Fraction(0): (1, 5),
        Fraction(1, 4): (3, 10),
        Fraction(1, 3): (4, 11),
        Fraction(3, 8): (5, 13),
        Fraction(2, 5): (3, 7),
    }
    for n in range(1, 10):
        for a in words(n):
            data = jump_data(a)
            c, peak, _t, _d = data
            result = classify(*data)
            hist[str(result)] += 1
            longest = max(
                map(
                    len,
                    "".join("1" if x == peak else "0" for x in c.values()).split("0"),
                )
            )
            half = any(direct(a, peak, 2, 16, [(1, p)])[0] for p in (7, 8, 9))
            require(half == (result is not None), "half-cell decision")
            if half:
                require(longest <= 4, "long run")
                runs[longest] += 1
            if isinstance(result, Fraction):
                s, q = trial[result]
                require(
                    any(direct(a, peak, q, 100, [(s, p)])[0] for p in (50, 49)),
                    "above the cutoff",
                )
                if result:
                    s, q = result.as_integer_ratio()
                    for p in (1, 2, 3, 4):
                        require(
                            not direct(a, peak, q, 4, [(s, p)])[0], "cutoff endpoint"
                        )
            if n <= 6:
                for terms in ([(1, 2), (3, 3), (6, 6)], [(2, 4), (5, 1)], [(6, 12)]):
                    check_identity(a, data, 12, 12, terms)
                    identity += 1
    print("one representative per color swap", sum(hist.values()), dict(hist))
    print("passing by longest run", dict(runs), "mixture profiles", identity)
    for word in (
        "101101000111000110",
        "101100011100010110",
        "111010011100100010",
        "11110100010010",
        "11011100010100",
    ):
        endpoint_example(word)


if __name__ == "__main__":
    main()
