"""Finite cases for GENERAL.md. Run with Python 3.12+ and assertions enabled."""

from collections import Counter
from itertools import combinations, combinations_with_replacement as multi, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'erdos-757-stability'))
from check_thirty_three import (TENS, allowed, bits, boundary, covers, degree,
                                pairs, parts, shadows)


def groups(H):
    # Each bit position in a shadow represents one minimum transversal.
    W = boundary(H)
    s = shadows(H)
    hit = {pair: s[p] | s[q] for pair in pairs(H, W) for p, q in [tuple(bits(pair))]}
    for a, b in combinations(hit, 2):
        if a & b:
            continue
        for x in W:
            if not (a | b) & x and not hit[a] & hit[b] & s[x]:
                yield x, a, b


def connected():
    totals = Counter()
    for name, H in parts():
        if name in ('X', 'Y'):
            choices = list(groups(H))
            assert len(choices) == 4 and len(set(map(sum, choices))) == 2
            assert list(degree(H).values()).count(1) == 1
            totals[name] += 1
            covers.cache_clear()
    assert totals == {'X': 16, 'Y': 16}
    print('Connected claw cases with two supports', totals)


def two_leaves():
    h, z = 1 << 10, 1 << 11
    count = 0
    for T in TENS:
        W = boundary(T)
        for a, b in combinations(pairs(T, W), 2):
            if a & b:
                continue
            for x in W:
                if x & (a | b):
                    continue
                K = T + (h | z | x, h | a, h | b)
                if allowed(K) and list(degree(K).values()).count(1) >= 2:
                    count += 1
                    assert covers(K)[0] != 5
        covers.cache_clear()
    assert count
    print('Two-leaf extensions of tens', count)


def eight_points(H=(), n=0, last=()):
    # Sorted triples, using consecutive labels on first occurrence.
    if len(H) == 5:
        if n == 8 and covers(H)[0] == 3:
            yield H
        return
    for triple in combinations(range(min(8, n + 3)), 3):
        if triple <= last:
            continue
        m = max(n, triple[-1] + 1)
        if not set(range(n, m)) <= set(triple):
            continue
        new = H + (sum(1 << x for x in triple),)
        if allowed(new):
            yield from eight_points(new, m, triple)


def key(H):
    # Sorted columns of the edge-point incidence matrix, minimized over row order.
    return min(tuple(sorted(sum(1 << i for i, e in enumerate(P) if e & v)
                            for v in degree(H))) for P in permutations(H))


def extensions(B):
    H = B + (7 << 8,)  # the single triple
    centre = 1 << 11
    choices = list(groups(H))
    assert all(any(t & x for t in covers(B)[1]) for x in degree(B))

    def extend(i, edges, prev, need, twice):
        # Points in need require one or two contacts. Those in twice require two.
        u = 1 << (12 + i)
        for a, b, c in choices:
            support = a | b | c
            if a <= prev or support & ~need:
                continue
            new = edges + (a | centre | u, b | u, c | u)
            remaining = (need ^ support) | twice
            if i == 2:
                assert not remaining
                if allowed(new):
                    yield new
            elif i == 0 or remaining.bit_count() == 5:
                yield from extend(i+1, new, a, remaining, twice & ~support)

    yield from extend(0, H, 0, sum(boundary(H)), sum(v for v, d in degree(H).items() if d == 1))


def short_cover(H):
    # Find a witness with three points in B, one in the single triple,
    # one of v or the three centres, and at most one more arbitrary point.
    for T in covers(H[:5])[1]:
        for a in bits(7 << 8):
            for b in bits(15 << 11):
                rest = (1 << 15) - 1
                for e in H:
                    if not e & (T | a | b):
                        rest &= e
                if rest:
                    return True
    return False


def single():
    small = list(eight_points())
    reps = {key(K): K for K in small}
    assert (len(small), len(reps)) == (86, 2)
    count = 0
    for K in reps.values():
        for H in extensions(K):
            assert set(degree(H).values()) == {3}
            assert short_cover(H)
            count += 1
    assert count == 1116
    print('Single-triple case, labelled lists, classes and extensions', len(small), len(reps), count)


def assignments(weights):
    J = range(len(weights))
    cap = [2 if w == 4 else 1 for w in weights]

    def possible(rows):
        # A single triple cannot meet two links in one group or give
        # two contacts on the extra link.
        return all(weights[j] != 2 or sum(e.count(j) for e in rows) <= 1 for j in J)

    groups = [(a, b, c) for a in multi(J, 1) for b, c in multi(multi(J, 2), 2)
              if possible((a, b, c))]
    total = enough = 0
    for extra in multi(J, 3):
        if not possible([extra]):
            continue

        def fits(group):
            return any(all(t.count(j) <= cap[j] for j in J) for t in product(*group, extra))

        for a, b in multi([g for g in groups if not fits(g)], 2):
            total += 1
            links = a + b + (extra,)
            if all(sum(e.count(j) for e in links) >= 3 for j in J):
                enough += 1
                assert any(sum(j in e for e in links) <= cap[j] for j in J)
    return total, enough


def triangle_free():
    table = {s: assignments(s) for k in (3, 4) for s in multi((0, 2, 4), k)
             if sum(s) >= 9 and k + s.count(4) <= 6}
    assert table == {(2, 4, 4): (101, 0), (4, 4, 4): (207, 3),
                     (0, 2, 4, 4): (5462, 0), (2, 2, 2, 4): (77, 0),
                     (2, 2, 4, 4): (214, 0)}
    print('Triangle-free cases by weight bound', table)


def equality():
    from check_thirty_three import triples

    examples = [triples("012 034 056 135 146 237 458 678"),
                triples("012 034 056 135 146 278 367 458"),
                tuple(sum(1 << ((x+i) % 13) for x in (0, 1, 3)) for i in range(13))]
    for H in examples:
        D = degree(H)
        t, opts = covers(H)
        assert allowed(H) and min(D.values()) >= 2
        assert 11*t == 3*len(D) + 2*len(H) + 1
        assert all(any(T & p and T & q for T in opts) for p, q in combinations(D, 2))
        print('Equality, order, size, transversal number and minimum covers', len(D), len(H), t, len(opts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    connected()
    two_leaves()
    single()
    triangle_free()
    equality()
