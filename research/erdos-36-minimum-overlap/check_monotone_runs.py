"""Exact author checks for monotone-runs.md."""

import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_real_exchange_cutoff import corr, exchange, require, slope


def data(a):
    size = len(a)
    b = [1 - t for t in a]
    c = {k: corr(a, b, k) for k in range(-size, size + 1)}
    m = max(c.values())
    return c, m, [k for k in c if c[k] == m]


def qualifies(a, c, m):
    for sign in (1, -1):
        x = a if sign == 1 else a[::-1]
        for i in range(1, len(a) - 1):
            if c[sign * i] != m or c[sign * (i + 1)] != m:
                continue
            if c[sign * (i - 1)] == m:
                if c[-sign * (i + 1)] + c[-sign * (i - 1)] != 2 * c[-sign * i]:
                    return False
                if x[i] < x[i - 1]:
                    return False
            if (
                a[0] != a[-1]
                and x[i] - x[-1 - i] == -1
                and x[i - 1] - x[-i] == 1
                and c[sign * (i - 1)] == m - 1
            ):
                return False
            if (
                x[i] - x[-1 - i] == 1
                and x[i + 1] - x[-2 - i] == -1
                and c[sign * (i + 2)] == m - 1
            ):
                return False
    return True


def directions(a):
    size = len(a)
    n = size // 2
    v = [x - y for x, y in zip(a, a[::-1])]
    if v[0]:
        width = max(a.index(1 - a[0]), a[::-1].index(1 - a[-1]))
        for s in range(1, n + 1):
            weights = Counter({s: 1})
            if s > width:
                weights[size - s] += 1
                weights[size - 1] -= sum(v[:s]) * v[0]
            yield 2 * n + s, weights, "opposite" if s > width else "short"
        return
    d = next((i for i, t in enumerate(v) if t), n)
    h = min(a.index(0), a[::-1].index(0))
    unequal = h == d and d < n
    special = h < d < n
    f = next((i for i in range(n) if not a[i] and not a[-1 - i]), n)
    for s in range(1, n + 1):
        weights = Counter({s: 1})
        power = 2 * n + s
        name = "cycle"
        if special:
            power = 4 * n if s == 1 else (6 * n + s if s <= d else 11 * n + s)
        if unequal and s <= f:
            name = "short"
        elif unequal and s == f + 1:
            name = "reset"
            weights[s] = 4 * size
            weights[size - s] += 4 * size + 1
            weights[size - s + 1] -= 4 * size + 1
        elif special and s == d + 1:
            name = "bridge"
        else:
            weights[size - s] += 1
            if d < s:
                name = "corrected"
                weights[size - 1 - d] -= sum(v[:s]) * v[d]
        yield power, weights, name


def certificate(a, stats, replay=False):
    size = len(a)
    n = size // 2
    require(sum(a) == n, "balance")
    if next((x for x, y in zip(a, a[::-1]) if x == y), 1) == 0:
        a = [1 - t for t in a]
    c, m, peaks = data(a)
    if not qualifies(a, c, m):
        require(not replay, "test did not apply")
        return
    stats["same" if a[0] == a[-1] else "different"] += 1
    stats["passed"] += 1
    stats["contacts"] += len(peaks)
    steps = list(directions(a))
    cols = {s: exchange(a, s) for _, weights, _ in steps for s in weights}
    changes = {}
    tags = {}
    free = set()
    for p, weights, name in steps:
        require(
            p not in changes and 0 not in weights and size not in weights, "schedule"
        )
        u = [sum(t * cols[s][i] for s, t in weights.items()) for i in range(size)]
        require(sum(u) == 0, "balance")
        for i, x in enumerate(u):
            if x and i not in free:
                require((1 - 2 * a[i]) * x > 0, "first cell movement")
                free.add(i)
        changes[p] = u
        tags[p] = name
    detail = []
    for k in peaks:
        coeff = Counter()
        for p, u in changes.items():
            coeff[p] += slope(a, k, u)
            for q, w in changes.items():
                coeff[p + q] -= corr(u, w, k)
        lead = min((p for p, z in coeff.items() if z), default=0)
        require(coeff[lead] < 0, ("no drop", a, k, lead, coeff[lead]))
        tag = tags.get(lead, "quadratic")
        stats[tag] += 1
        detail.append((k, tag, coeff[lead]))
    if replay:
        # Clear the denominator of a small rational amplitude and every weight.
        den = 1 << (4 * max(changes))
        weights = Counter()
        for p, w, _ in steps:
            for s, b in w.items():
                weights[s] += b * (den >> (4 * p))
        total = den * n
        profile = [t * total for t in a]
        for s in range(1, size):
            z = den - n * weights[s]
            require(z >= 0, "ordinary weight")
            for i, x in enumerate(exchange(a, s)):
                profile[i] += z * x
        require(
            all(0 <= x <= total for x in profile) and sum(profile) == total * n, "box"
        )
        require(
            all(
                x
                == n
                * (
                    den * (1 - a[i])
                    - sum((den >> (4 * p)) * v[i] for p, v in changes.items())
                )
                for i, x in enumerate(profile)
            ),
            "complement",
        )
        other = [total - x for x in profile]
        require(max(corr(profile, other, k) for k in c) < m * total**2, "real peak")
        ends = set()
        for k in peaks:
            for i in range(size):
                if 0 <= i + k < size and a[i] and not a[i + k]:
                    ends.update([i, i + k])
        print("".join(map(str, a)), m, len(ends), detail)


def main():
    stats = Counter()
    for n in range(1, 10):
        for inside in combinations(range(1, 2 * n), n - 1):
            a = [int(i in inside or i == 0) for i in range(2 * n)]
            stats["words"] += 1
            certificate(a, stats)
    print(stats)
    samples = [
        "010111000000010010101011111111111010000001100101",
        "0110000000011110011111101111110011100000000101",
        "100000011010111011111010000101",
        "101110111111000000010001100000000100111111111001",
        "110100000000111111011111110110000000011001",
        "101000000110110010100101111111111000001001",
        "110000111111010000000000101101111111000101",
        "10000001101111101110011110000001",
        "1000001111111100100011000011",
    ]
    for word in samples:
        certificate(list(map(int, word)), Counter(), True)


if __name__ == "__main__":
    main()
