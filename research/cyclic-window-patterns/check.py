"""Exact finite checks for the classification of cyclic permutations with k consecutive k-patterns.

The proof in PROOF.md does not use this program. Standard library only.

  python3 check.py            families, realisations and all cyclic permutations of length at most 9
  python3 check.py K N        also: search every cyclic permutation of length K+1..N with exactly K
                              patterns, length K windows (backtracking over window patterns)
"""
import sys
from itertools import permutations
from math import gcd, factorial


def red(w):
    s = sorted(w)
    return tuple(s.index(v) + 1 for v in w)


def windows(x, k):
    n = len(x)
    y = x + x
    return frozenset(red(y[t:t + k]) for t in range(n))


def rotations(p):
    return frozenset(p[i:] + p[:i] for i in range(len(p)))


def phi(m):
    return sum(gcd(i, m) == 1 for i in range(1, m + 1))


def pairs(k):
    return [(a, b) for a in range(1, k) for b in range(1, k) if gcd(a, b) == 1 and a + b >= k]


def vset(k, a, b):
    n = a + b
    m = pow(a, -1, n)
    w = red([p * m % n for p in range(k)])
    return frozenset(tuple((v + c - 1) % k + 1 for v in w) for c in range(k))


def families(k):
    pos = {rotations((1,) + q) for q in permutations(range(2, k + 1))}
    val = {ab: vset(k, *ab) for ab in pairs(k)}
    assert len(pos) == factorial(k - 1)
    assert len(set(val.values())) == len(val) == sum(phi(j) for j in range(1, k))
    for (a, b), s in val.items():
        assert len(s) == k and (s in pos) == (a + b == k)
    union = pos | set(val.values())
    assert len(union) == factorial(k - 1) + len(val) - phi(k)
    return pos, val, union


def realise(k, pos, val):
    for s in pos:
        p = min(s)
        for q in (1, 2, 3):
            x = [q * (p[i] - 1) + j for j in range(q) for i in range(k)]
            assert windows(x, k) == s
    first = {}
    for ab, s in val.items():
        good = [n for n in range(k, 4 * k * k)
                if any(gcd(M, n) == 1 and windows([t * M % n for t in range(n)], k) == s for M in range(1, n))]
        last_bad = max([n for n in range(k, 4 * k * k) if n not in good], default=k - 1)
        assert last_bad < 4 * k * k - 1
        first[ab] = last_bad + 1
    return first


def exhaustive(top):
    fam = {k: families(k) for k in range(2, top + 1)}
    for n in range(2, top + 1):
        seen = {k: set() for k in range(2, n + 1)}
        for q in permutations(range(1, n)):
            x = (0,) + q
            for k in seen:
                s = windows(x, k)
                assert len(s) >= k
                if len(s) == k:
                    seen[k].add(s)
        for k, found in seen.items():
            pos, val, union = fam[k]
            assert found <= union
            v = set(val.values())
            if n % k == 0:
                assert pos <= found
            else:
                assert found <= v
        print("length", n, "sets of size k found:", {k: len(f) for k, f in seen.items()}, flush=True)


def search(k, top):
    """All sets of k patterns that occur as the window set of a cyclic permutation of length k+1..top."""
    pos, val, union = families(k)
    pats = list(permutations(range(1, k + 1)))
    ext = {}
    for p in pats:
        ext.setdefault(red(p[:-1]), []).append(p)
    suf = {p: red(p[1:]) for p in pats}
    order = {p: sorted(range(k), key=lambda i: p[i]) for p in pats}
    total = set()
    for n in range(k + 1, top + 1):
        found = set()

        def add(reach, t, p):
            o, r = order[p], reach[:]
            for i in range(k - 1):
                a, b = (t + o[i]) % n, (t + o[i + 1]) % n
                if r[a] >> b & 1:
                    continue
                if a == b or r[b] >> a & 1:
                    return None
                m = r[b] | 1 << b
                for z in range(n):
                    if z == a or r[z] >> a & 1:
                        r[z] |= m
            return r

        def rec(t, last, first, lo, hi, reach):
            if t == n:
                if red(first[:-1]) == suf[last] and len(lo) == k:
                    found.add(frozenset(lo.values()))
                return
            for p in ext[suf[last]]:
                i, j = p.index(1), p.index(k)
                if lo.get(i, p) != p or hi.get(j, p) != p:
                    continue
                r = add(reach, t, p)
                if r is not None:
                    rec(t + 1, p, first, {**lo, i: p}, {**hi, j: p}, r)

        for p in pats:
            if p[0] == 1:
                rec(1, p, p, {0: p}, {p.index(k): p}, add([0] * n, 0, p))
        assert found <= union
        total |= found
        print("k", k, "length", n, "sets", len(found), flush=True)
    print("k", k, "all sets found lie in the two families; found", len(total), "of", len(union))


if __name__ == "__main__":
    for k in range(2, 8):
        pos, val, union = families(k)
        print("k", k, "rotation classes", len(pos), "other sets", len(union) - len(pos), "total", len(union))
        if k <= 5:
            print("   lengths from which V_k(a,b) always occurs:", realise(k, pos, val))
    exhaustive(9)
    if len(sys.argv) == 3:
        search(int(sys.argv[1]), int(sys.argv[2]))
