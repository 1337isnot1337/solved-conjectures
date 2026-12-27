"""Hilbert functions of the constructions in PROOF.md, GAPS.md and SOCLE.md.

usage: check_level_gaps.py            run every case below
       check_level_gaps.py e k t [p]  one SOCLE.md case in characteristic p

Builds the forms in divided powers, contracts them by every monomial dividing
a term, and finds all dimensions by exact elimination over a prime field or
the rationals (p = 0). The block structure used in the proofs is not assumed.
This confirms the values that occur. The missing values are excluded by proof.
"""
import sys
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def check(ok, *detail):
    if not ok:
        raise SystemExit(f"FAILED {detail}")


def N(j, k):
    return 0 if j < 0 else comb(k + j - 1, j)


def rank(rows, p):
    pivots = {}
    for row in rows:
        row = {m: (c % p if p else Fraction(c)) for m, c in row.items()}
        row = {m: c for m, c in row.items() if c}
        while row:
            m = max(row)
            if m not in pivots:
                inv = pow(row[m], -1, p) if p else 1 / row[m]
                pivots[m] = {a: (c * inv % p if p else c * inv) for a, c in row.items()}
                break
            lead = row[m]
            for a, c in pivots[m].items():
                v = row.get(a, 0) - lead * c
                if p:
                    v %= p
                if v:
                    row[a] = v
                else:
                    row.pop(a, None)
    return len(pivots)


def contractions(form, d):
    """Contractions of a sum of distinct monomials (sorted tuples) by degree d."""
    out = {}
    for term in form:
        for idx in combinations(range(len(term)), d):
            divisor = tuple(term[i] for i in idx)
            rest = tuple(term[i] for i in range(len(term)) if i not in idx)
            out.setdefault(divisor, {})[rest] = 1
    return out.values()


def hilbert(forms, e, p):
    return tuple(rank((row for f in forms for row in contractions(f, e - j)), p)
                 for j in range(e + 1))


def build(base, e, k, t, power):
    """t forms, each a sum of new variables times the base monomials in 1..k."""
    check(len(set(base)) == len(base), base)
    forms = [[m + (k + 1 + i * len(base) + l,) for l, m in enumerate(base)]
             for i in range(t)]
    if power:
        forms[0].append((k,) * e)
    return forms


def monomials(d, k):
    return combinations_with_replacement(range(1, k + 1), d)


def spread(k, size):
    """All cubes and y_i^2 y_j for i < j, completed to the given size."""
    first = [(i, i, i) for i in range(1, k + 1)]
    first += [(i, i, j) for i in range(1, k + 1) for j in range(i + 1, k + 1)]
    rest = [m for m in monomials(3, k) if m not in first]
    return (first + rest)[:size]


def pencil(k, p):
    n, size = N(2, k), N(3, k - 1) + k - 1
    low = list(monomials(3, k - 1)) + [(i, i, k) for i in range(1, k)]
    got = [hilbert(build(low, 4, k, 2, True), 4, p),
           hilbert(build(spread(k, size), 4, k, 2, False), 4, p)]
    check(got == [(1, 2 * size + k, h, size + 2 * k, 2) for h in (3 * n - 2, 3 * n)], got)
    print(f"PROOF k={k} p={p}:", *got, flush=True)


def quartic(k, t, p):
    n, size = N(2, k), N(3, k) - k
    check(2 <= t and 6 * t < (k + 1) * (k + 2), k, t)
    low = [m for m in monomials(3, k) if m.count(k) <= 1]
    got = [hilbert(build(low, 4, k, t, False), 4, p),
           hilbert(build(low, 4, k, t, True), 4, p),
           hilbert(build(spread(k, size), 4, k, t, False), 4, p)]
    middle = ((t + 1) * (n - 1), (t + 1) * n - t, (t + 1) * n)
    check(got == [(1, t * size + k, h, size + t * k, t) for h in middle], got)
    print(f"GAPS k={k} t={t} p={p}:", *got, flush=True)


def outside(e, k, upper):
    """Degree e-1 monomials outside I^A, or outside I^B for the upper value."""
    for m in monomials(e - 1, k):
        in_j = m.count(k) >= 2 or m.count(2) >= 3
        removed = (m.count(k) == 2 and m.count(1) == e - 3) if upper else m.count(2) == e - 1
        if removed or not in_j:
            yield m


def higher(e, k, t, p=2):
    g = {j: N(j - 2, k) + N(j - 3, k) - N(j - 5, k) - 1 for j in range(3, e)}
    s = {j: N(j, k) - g[j] for j in g}
    n, size = N(2, k), s[e - 1]
    check(e >= 5 and k >= 3 and t >= 2, e, k, t)
    check(N(e - 1, k - 1) * k <= size * (k - 1) and (t - 1) * k < size, e, k, t)
    check(g[e - 1] < N(e - 3, k) + N(e - 3, k - 1), e, k, t)
    gap = range(t * (n - 1) + N(e - 2, k) + 1, t * n + s[e - 2])
    check(len(gap) == t - g[e - 2] - 1 >= 1, e, k, t)
    entries = [1, t * size + k, t * s[e - 2] + n]
    entries += [t * s[e - j] + s[j] + 1 for j in range(3, e - 2)]
    got = []
    for upper, value in ((False, t * (n - 1) + s[e - 2] + 1), (True, t * n + s[e - 2])):
        base = list(outside(e, k, upper))
        check(len(base) == size, len(base), size)
        got.append(hilbert(build(base, e, k, t, True), e, p))
        check(got[-1] == (*entries, value, size + t * k, t), got)
    check(got[0][e - 2] < gap[0] and gap[-1] < got[1][e - 2], got)
    print(f"SOCLE e={e} k={k} t={t} p={p}:", *got, f"missing {gap[0]}..{gap[-1]}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        higher(*map(int, sys.argv[1:]))
    else:
        for p in (0, 2, 3, 5):
            pencil(3, p)
        pencil(4, 2)
        for case in ((3, 2, 0), (3, 2, 2), (3, 3, 2), (4, 3, 3), (4, 4, 2)):
            quartic(*case)
        for case in ((5, 4, 6, 0), (5, 4, 6, 2), (5, 5, 9, 3), (5, 6, 14, 2), (6, 6, 28, 2)):
            higher(*case)
        print("All constructed Hilbert functions agree with the theorems.")
