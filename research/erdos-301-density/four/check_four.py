"""Exact finite checks for the four-position arguments. Run with assertions."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transfer.check_transfer import lift, primes, rank


V = frozenset(range(4))
EDGES = tuple(map(frozenset, combinations(sorted(V), 2)))
TRIPLES = tuple(V - {i} for i in sorted(V))
PATH = frozenset(map(frozenset, ((0, 1), (1, 2), (2, 3))))
TRIANGLE = frozenset(e for e in EDGES if 0 not in e)
CYCLE = PATH | {frozenset((0, 3))}
PAW = frozenset(map(frozenset, ((0, 1), (0, 2), (1, 2), (0, 3))))
P = primes(59)


@cache
def log_lower(x):
    """Lower bound log(x) by a partial sum in z=(x-1)/(x+1)."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    return sum(2 * z**j / j for j in range(1, 300, 2))


def check_saving(active, omitted, dim, z):
    bound = sum(prod(z[i] for i in m) for m in active) - dim - omitted
    # -log(z) = log(1/z). Use the positive series and a geometric tail.
    for a in z:
        w = (1 - a) / (1 + a)
        bound += log_lower(1 / a) + 2 * w**301 / (301 * (1 - w*w))
    assert bound < Q(-1, 20), (active, bound)


def active_masks():
    counts = Counter()
    for g, u, a, b, c in product((0, 1), repeat=5):
        if c < max(a, b) or not (u or c):
            continue
        tags = [(g, V), (u, TRIPLES[0])]
        for i, x in enumerate((a, b, c), 1):
            tags.append((x, V - {0, i}))
        active = [m for q, m in tags if q]
        omitted = [TRIPLES[i] for i in (1, 2, 3)
                   if u or any(x for x, m in tags[2:] if i in m)]
        assert len(omitted) in (2, 3)
        t = Q(9, 20) if len(omitted) == 3 else Q(3, 5)
        check_saving(active + omitted, len(omitted), 1, (Q(1), t, t, t))
        counts["triangle"] += 1

    for g, x, y, z, u, v in product((0, 1), repeat=6):
        if max(z, u) != max(x, v) or x > max(y, u) or z > max(y, v):
            continue
        if not (x or y or z or u or v):
            continue
        mask = [g, x, y, z, u, v]
        rows = ((1, 1, 2, 0, 1, 2), (0, -1, 0, 1, 1, -1))
        dim = rank([[a for a, b in zip(row, mask) if b] for row in rows])
        assert dim == 1 + bool(x or z or u or v)
        base = [V, {0, 1}, {1, 2}, {2, 3}, TRIPLES[0], TRIPLES[3]]
        active = [m for a, m in zip(mask, base) if a]
        B, C = max(u, y), max(v, y)
        assert B or C
        if B:
            active.append(TRIPLES[1])
        if C:
            active.append(TRIPLES[2])
        if dim == 2 and B and C:
            weights = [Q(4, 5), Q(3, 8), Q(3, 8), Q(4, 5)]
        else:
            weights = [Q(3, 5)] * 4
            weights[3 if dim == 1 else (1 if not B else 2)] = Q(1)
        check_saving(active, B + C, dim, weights)
        counts["path"] += 1
    return counts


def rename(m, perm):
    return frozenset(perm[i] for i in m)


def image(G, perm):
    return frozenset(rename(e, perm) for e in G)


def weights(G):
    for perm in permutations(range(4)):
        cycle = image(CYCLE, perm)
        if cycle <= G:
            r = {e: 26 for e in cycle}
            r.update({m: 14 for m in TRIPLES})
            r[V] = 6
            for e in G - cycle:
                r[e] = 1
                for i in e:
                    r[TRIPLES[i]] += 1
                r[V] -= 2
            break
    else:
        perm = next(s for s in permutations(range(4)) if image(PAW, s) == G)
        marks = [{0, 1}, {0, 2}, {1, 2}, {0, 3}, *TRIPLES, V]
        r = {rename(m, perm): x for m, x in
             zip(marks, [14, 14, 22, 26, 34, 16, 16, 6, 8], strict=True)}
    r = {m: Q(x, 100) for m, x in r.items()}
    for i in V:
        assert sum(a for m, a in r.items() if i in m) == 1
    assert sum(a * (1 + log_lower(1/a)) for a in r.values()) - 1 > Q(31, 10)
    return r


def projection(G, r, root, counts):
    F = [e for e in G if root not in e]
    I = sorted(V - {root})
    if len(F) == 1:
        I = sorted(F[0]) + sorted(V - F[0] - {root})
    free = [m for m in r if root not in m]
    containing = [m for m in r if root in m]
    assert sum(r[m]**2 for m in free) < 1

    def diff(m):
        a, b, c = [int(i not in m) for i in I]
        return a-b, c-a

    assert len({diff(m) for m in containing}) == len(containing)
    assert len({diff(m) for m in free}) == len(free)
    assert diff(V - {root}) == (0, 0)
    assert rank([list(diff(e)) for e in F]) == min(2, len(F))
    if len(F) > 1:
        for pair in map(frozenset, combinations(I, 2)):
            assert any(len(e & pair) == 1 for e in F)
        counts["connected projection"] += 1
    else:
        probs = Counter()
        for m in containing:
            probs[diff(m)[0]] += r[m]
        assert [probs[j] for j in (-1, 0, 1)] == [Q(3, 10), Q(4, 10), Q(3, 10)]
        b = r[F[0]]
        assert b == Q(22, 100)
        assert sum(x*log_lower(1/x) for x in probs.values()) > Q(108, 100)
        extra = sum(r[m]*log_lower(probs[diff(m)[0]]/r[m]) for m in containing)
        assert extra + b*log_lower(1/b) > Q(110, 100)
        assert Q(99, 100)*Q(107, 100) > 1 + b*b
        counts["one-edge projection"] += 1

    for M, N in product(containing, repeat=2):
        d1, d2 = diff(M)
        f1, f2 = diff(N)
        assert abs(d1 - f1) <= 2
        if d1 == f1:
            assert (d2 == f2) == (M == N)
        counts["root label comparisons"] += 1

    # Shared free primes give rank two except for the proportional rows.
    for left, right in product(free, repeat=2):
        for p in (3, 5, 7):
            a = [int(j in left) for j in I]
            for values in product(range(1, p), repeat=len(right)):
                col = dict(zip(sorted(right), values))
                b = [col.get(j, 0) for j in I]
                minors = [(a[i]*b[j]-a[j]*b[i]) % p for i, j in combinations(range(3), 2)]
                if not any(minors):
                    assert left == right
                if left == right and len(left) == 2:
                    assert sum(x != 0 for x in minors) <= 1
                counts["modular row comparisons"] += 1


def construct(G, head, counts):
    """One CRT example for each graph and sign choice, with all triples."""
    tags = [e for e in EDGES if e in G] + list(TRIPLES) + [V]
    marks = dict(zip(tags, P[5:5+len(tags)], strict=True))
    W = prod(marks.values())
    U = [prod(p for m, p in marks.items() if i not in m) for i in range(4)]
    others = sorted(V - {head})
    residues = {i: [] for i in others}
    for p in P[:5+len(tags)]:
        a = [i for i in others if U[i] % p]
        assert a
        modulus = p*p if U[head] % p == 0 else p
        values = {i: pow(U[i], -1, modulus) if i in a else 1 for i in others}
        if modulus > p:
            i = a[0]
            s = sum(U[j]*values[j] for j in others if j != i)
            values[i] = (U[head]-s)*pow(U[i], -1, modulus) % modulus
        elif len(a) % p == 0:
            assert p > 2
            values[a[0]] *= -1
        for i in others:
            assert values[i] % p
            residues[i].append((modulus, values[i]))

    m = [0] * 4
    period = prod(x for x, _ in residues[others[0]])
    for j, i in enumerate(others):
        m[i] = lift(residues[i]) + (j+1)*period
    for _ in range(1000):
        m[head], rem = divmod(sum(U[i]*m[i] for i in others), U[head])
        assert rem == 0
        if all(gcd(m[i], m[j]) == 1 for i, j in combinations(V, 2)):
            break
        m[others[0]] += period
        m[others[1]] += 3 * period
        m[others[2]] += 7 * period
    else:
        raise AssertionError("CRT example needs another lift")
    assert gcd(prod(m), W*2310) == 1
    n = [(W//U[i]) * (prod(m)//m[i]) for i in range(4)]
    assert len(set(n)) == 4 and gcd(*n) == marks[V]
    assert Q(1, n[head]) == sum(Q(1, n[i]) for i in others)
    for tag, p in marks.items():
        assert frozenset(i for i, x in enumerate(n) if x % p == 0) == tag
    u = [m[i]*marks[V-{i}] for i in range(4)]
    c = [-1 if i == head else 1 for i in range(4)]
    for i in V:
        assert n[i] == (marks[V] * prod(marks[e] for e in G if i in e)
                        * prod(u[j] for j in V-{i}))
        assert U[i]*m[i] == u[i]*prod(marks[e] for e in G if i not in e)
    counts["CRT identities"] += 1
    if len(G) != 3:
        return
    for a, b, j, d in permutations(range(4)):
        if image(PATH, (a, b, j, d)) == G:
            x, y, z = (marks[frozenset(e)] for e in ((a,b), (b,j), (j,d)))
            w, rem = divmod(c[a]*y*u[a]+c[b]*u[b], x)
            assert not rem and w and c[j]*u[j]+c[d]*y*u[d] == -z*w
            assert c[a]*z*u[a]+c[d]*x*u[d]
            counts["path directions"] += 1
        if image(TRIANGLE, (a, b, j, d)) == G:
            x, y, z = (marks[V-{a, i}] for i in (b, j, d))
            s = c[a]*x*y*z*u[a]+c[d]*z*u[d]
            assert s and gcd(x, c[j]*y) == 1
            assert s + c[b]*x*u[b] + c[j]*y*u[j] == 0
            assert (s + c[j]*y*u[j]) % x == 0
            counts["triangle orderings"] += 1


def main():
    assert __debug__
    counts = Counter()
    for flags in product((0, 1), repeat=6):
        G = frozenset(e for e, use in zip(EDGES, flags) if use)
        counts["labeled graphs"] += 1
        if len(G) >= 4:
            r = weights(G)
            for i in V:
                projection(G, r, i, counts)
        else:
            compatible = all(not e & f for e, f in combinations(G, 2))
            common = any(all(i in e for e in G) for i in V)
            assert compatible or common or any(
                image(S, p) == G for p in permutations(range(4)) for S in (PATH, TRIANGLE))
        for head in V:
            construct(G, head, counts)
    assert counts["connected projection"] + counts["one-edge projection"] == 88
    print("Active masks", dict(active_masks()))
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    main()
