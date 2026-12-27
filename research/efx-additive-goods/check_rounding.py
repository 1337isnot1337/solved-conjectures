#!/usr/bin/env python3
"""Exact checks of the rounding lemma, independent of Li's input theorems.

These are arithmetic regression tests, not an enumeration of all instances.
Triples list counts (or per-copy values) in order A, B, C. An input need
only satisfy (1)-(2) of the rounding proof, not be a full offer witness.
"""

from collections import Counter
from random import Random


def ceiling(a, b):
    return -((-a) // b)


def value(row, bundle):
    return sum(x * y for x, y in zip(row, bundle))


def check(rows, old, low, high):
    e, n, t = rows
    E, N, T = old
    c = e[2]
    assert c == n[2] == t[2] and all(b > max(a, c) for a, b, c in rows)
    assert 0 < t[0] * high < c < n[0] * high
    assert n[0] * low < c < e[0] * low and high > low > 0
    assert E[0] >= low and N[0] >= high and E[1] == N[1] == 0
    assert T == (0, 2, 0)
    de = value(e, T) - value(e, E)
    dt = value(t, T) - value(t, N)
    assert 0 < de < (high - low) * e[0]
    assert 0 < dt < c - high * t[0]
    assert value(e, E) > value(e, N) + c
    assert value(n, N) > value(n, T)
    assert 0 < value(n, N) - value(n, E) <= c - low * n[0]
    assert value(t, N) > value(t, E) + (high - low) * t[0]

    def restore(row, floor, b_count, c_count):
        need = floor - b_count * row[1] - c_count * row[2]
        return (max(0, ceiling(need, row[0])), b_count, c_count)

    P = restore(e, value(e, E), 1, E[2] // 2)
    Q = restore(t, value(t, T), 1, N[2] // 2 + 1)
    Z = restore(n, value(n, N), 0, E[2] + N[2] + 1 - P[2] - Q[2])
    new = (P, Z, Q)
    leftovers = tuple(sum(x[i] for x in old) + int(i == 2)
                      - sum(x[i] for x in new) for i in range(3))
    assert leftovers[0] >= 0 and leftovers[1:] == (0, 0)
    assert all(min(bundle) >= 0 for bundle in new)
    for i, row in enumerate(rows):
        floor = value(row, old[i])
        assert value(row, new[i]) > floor or (i == 1 and Z == N)
        for j, bundle in enumerate(new):
            if i != j:
                for h, count in enumerate(bundle):
                    if count:
                        assert value(row, bundle) - row[h] < floor
    return E[2] % 2, N[2] % 2, int(Q[0] > 0), int(Z != N)


def main():
    rng = Random(2451)
    # A and C have even integer values; B is odd. The half denominator
    # 10007 is prime and exceeds every C count in the construction.
    c = 20014
    coverage = Counter()
    attempts = 0
    while sum(coverage.values()) < 10000:
        attempts += 1
        assert attempts < 1000000
        low = rng.randint(1, 6)
        high = low + rng.randint(1, 11)
        an = 2 * rng.randint(10007 // high + 1, 10006 // low)
        at = 2 * rng.randint(1, 10006 // high)
        ae = 2 * rng.randint(10007 // low + 1, 30021)
        q = rng.randint(1, 19)
        least = low + ceiling((q - 1) * c, an)
        most = (q * c - 1) // an
        if most < least:
            continue
        p = rng.randint(least, most)
        if p * ae <= (q + 1) * c or (p + high - low) * at >= q * c:
            continue
        N = (high + rng.randint(0, 39), 0, q + rng.randint(0, 19))
        E = (N[0] + p, 0, N[2] - q)
        T = (0, 2, 0)

        def odd_b(a, base, shift):
            twice = base[0] * a + base[2] * c + shift
            return (twice // 2) | 1

        be = odd_b(ae, E, rng.randrange(1, (high - low) * ae))
        bt = odd_b(at, N, rng.randrange(1, c - high * at))
        if not 0 < 2 * be - E[0] * ae - E[2] * c < (high - low) * ae:
            continue
        if not 0 < 2 * bt - N[0] * at - N[2] * c < c - high * at:
            continue
        n_cap = (N[0] * an + N[2] * c - 1) // 2
        if min(n_cap, be, bt) <= c or be <= ae:
            continue
        bn = 2 * rng.randint(c // 2, (n_cap - 1) // 2) + 1
        rows = ((ae, be, c), (an, bn, c), (at, bt, c))
        coverage[check(rows, (E, N, T), low, high)] += 1
    print("E_C parity, N_C parity, Q has A, Z differs from N, cases")
    for key in sorted(coverage):
        print(*key, coverage[key])
    assert len({k[:3] for k in coverage}) == 8
    assert {k[-1] for k in coverage} == {0, 1}
    print(sum(coverage.values()), "exact instances passed")


if __name__ == "__main__":
    main()
