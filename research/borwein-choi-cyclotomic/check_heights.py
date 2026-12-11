"""Exact checks for the finite subcases of free.md and common.md.

The labels 0,...,6 are anonymous prime factors. Permuting them lets us
place the common primes first, then the rest of G, then the primes of
e/h, then the exterior primes. The loops do not assign sizes to labels.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


def parts(s):
    for size in range(len(s) + 1):
        for block in combinations(sorted(s), size):
            yield frozenset(block)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_small_distances():
    # d = uv with u < v < 2r, h <= ur, and an odd prime z | 2h-d.
    for r in (3, 5, 7):
        table = {}
        for u, v in combinations([p for p in range(3, 2*r, 2)
                                  if p != r and prime(p)], 2):
            d = u*v
            possible = []
            for h in range(d//2 + 1, min(d, u*r + 1)):
                if h % 2 == 0 or any(h % p == 0 for p in (u, v, r)):
                    continue
                if r == 7:
                    if prime(h):
                        possible.append(h)
                else:
                    n = 2*h - d
                    assert not any(n % z == 0 and prime(z) and z not in (u, v, r)
                                   and h % z for z in range(3, n+1, 2))
            table[u, v] = possible
    assert table == {(3, 5): [11, 13], (3, 11): [17, 19],
                     (3, 13): [], (5, 11): [29, 31],
                     (5, 13): [], (11, 13): [73]}
    # Exceptional exterior primes 3 and 5, and d prime.
    assert [(h, d, z) for h in (7, 11, 13) for d in range(h+2, 2*h, 2)
            if prime(d) for z in range(7, h, 2)
            if prime(z) and (2*h-d) % z == 0] == [(13, 19, 7)]
    assert [(p, q) for p in range(5, 78) for q in range(p+1, 78)
            if prime(p) and prime(q) and 77 <= p*q < 78] == [(7, 11)]


def check_supports():
    count = Counter()
    all_primes = frozenset(range(7))
    for g in range(2, 7):
        G = frozenset(range(g))
        for v in range(1, 8-g):
            V = frozenset(range(g, g+v))
            S = all_primes - G - V
            for size in range(min(3, g-2) + 1):
                Q = frozenset(range(size))
                for h in parts(G):
                    if not h or h == G:
                        continue
                    if Q and len(h-Q) >= len(G-Q)-1 and len(h) > len(G-Q)-1:
                        # Deleting one outside prime leaves at least h.
                        continue
                    e = h | V
                    for d in parts(G):
                        if Q and len(d-Q) >= len(G-Q)-1 and len(d) > len(G-Q)-1:
                            continue  # d would be at least 3h
                        if h <= d or d <= h:
                            continue
                        for z in parts(V):
                            if z == V:
                                continue  # z < h < V
                            for R in parts(S):
                                if not R and Q:
                                    continue  # F, (H.5)
                                f = d | z | R
                                # Each quotient must cover the lower row.
                                if any(not (x & Q) and len(x) < 3 for x in (e-f, f-e)):
                                    continue
                                # The complement of any two factors of a
                                # Q-free jump is at least h. Also d < 2h.
                                if not e & Q and len(V) < 2:
                                    continue
                                if not f & Q and len(f-d) < 2:
                                    continue
                                if not Q:
                                    assert len(e) in (3, 4) and len(f) in (3, 4)
                                    assert 2 <= len(S) <= 3 if len(e) == 3 else 1 <= len(S) <= 2
                                    if len(e) == 4:
                                        assert R == S and d-h == G-h
                                    count['free'] += 1
                                    continue
                                assert g+v+len(S) == 7 and 3 <= g <= 5
                                if len(S) == 3:
                                    assert h == Q and not d & Q and len(R) >= 2
                                if not z:
                                    count['common, z=1'] += 1
                                    continue
                                assert len(z) == 1
                                if len(S) == 2:
                                    assert g == 3 and h == Q and len(R) == 2, (g,Q,h,d,e,f,V,z,S)
                                elif g == 3:
                                    assert d == Q and len(h) == 1, (g,Q,h,d,e,f,V,z,S)
                                elif len(Q) == 2:
                                    assert h | d == Q and len(h) == len(d) == 1
                                elif h & Q:
                                    assert not d & Q and len(d) == 2 and not d & h
                                else:
                                    assert d & Q and len(h) == 2 and not d & h
                                count['common, z>1'] += 1
    return count


def check_ratios():
    # The coarse worst-case bounds for the two-exterior-prime groups.
    assert 10*(F(1, 4*8) + F(2*5, 4*38)) < 1
    assert 10*F(3, 2*38) < 1 and F(10, 2*8) < 1
    assert F(6, 10) < 1 and F(10, 14) < 1
    # The equality group in the free-row argument and the extra witness.
    def residues(p, h, allow_extra):
        return [k for k in range(1, p) if (2*k+h) % p
                and (allow_extra or (k+h) % p)]
    assert len(residues(3, 13, True)) == 1
    assert len(residues(5, 13, False)) == 2
    assert len(residues(5, 13, True)) == 3


if __name__ == '__main__':
    check_small_distances()
    check_ratios()
    print(dict(check_supports()))
    print('Small distances, supports and residue bounds passed.')
