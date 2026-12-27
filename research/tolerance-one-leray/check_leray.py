#!/usr/bin/env python3
"""Finite checks for PROOF.md (Leray numbers of 1-tolerance complexes).

Faces are bitmasks. All ranks are over the field with two elements. For random
complexes K the script computes the Leray number d of K and tests
  (1) reg k_E <= r(d+1-r) for the family E_Y of every set Y of r vertices
      (Proposition 6),
  (2) L(T_1(K)) <= floor((d+3)^2/4) - 1 (Theorem 2),
and it confirms the statements of Section 5 (both bounds are attained) for d <= 3.
The checks illustrate the proof and replace nothing in it. Every failure raises
an exception, also under python3 -O.
"""
import random
import sys


class CheckFailed(Exception):
    pass


def need(ok, text):
    if not ok:
        raise CheckFailed(text)


def size(x):
    return bin(x).count("1")


def rank2(rows):
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in basis:
                r ^= basis[h]
            else:
                basis[h] = r
                break
    return len(basis)


def closure(facets):
    faces = set()
    for f in facets:
        s = f
        while True:
            faces.add(s)
            if s == 0:
                break
            s = (s - 1) & f
    return faces


def reg(family, ground):
    """Regularity of the functor that is k on a convex family of subsets of
    ground: the largest s such that, for some W inside ground, the complex
    spanned by the members of the family inside W has cohomology at size s.
    For a nonvoid simplicial complex this is the Leray number."""
    best = None
    W = ground
    while True:
        layer = {}
        for f in family:
            if f & W == f:
                layer.setdefault(size(f), []).append(f)
        ranks = {}
        for s, fs in layer.items():
            index = {g: i for i, g in enumerate(layer.get(s + 1, []))}
            rows = []
            for f in fs:
                row, rest = 0, W & ~f
                while rest:
                    b = rest & -rest
                    rest ^= b
                    if f | b in index:
                        row |= 1 << index[f | b]
                rows.append(row)
            ranks[s] = rank2(rows)
        for s, fs in layer.items():
            if len(fs) - ranks[s] - ranks.get(s - 1, 0) > 0:
                best = s if best is None else max(best, s)
        if W == 0:
            break
        W = (W - 1) & ground
    return best


def tolerance(K, n, t):
    """T_t(K) on n vertices."""
    T = set(K)
    for _ in range(t):
        T |= {f | 1 << v for f in T for v in range(n)}
    return T


def family_E(K, n, Y):
    """All F outside Y with F + G a face exactly for the proper subsets G of Y."""
    U = ((1 << n) - 1) & ~Y
    out, F = [], U
    while True:
        if F | Y not in K and all(F | (Y & ~(1 << v)) in K
                                  for v in range(n) if Y >> v & 1):
            out.append(F)
        if F == 0:
            return out, U
        F = (F - 1) & U


def random_complex(n, rng):
    style = rng.randrange(3)
    full = (1 << n) - 1
    if style == 0:
        return closure([rng.randrange(1 << n) for _ in range(rng.randint(1, 7))])
    if style == 1:
        out = []
        for _ in range(rng.randint(2, 6)):
            f = full
            for v in rng.sample(range(n), rng.randint(1, 3)):
                f &= ~(1 << v)
            out.append(f)
        return closure(out)
    missing = []
    for _ in range(rng.randint(1, 5)):
        missing.append(sum(1 << v for v in rng.sample(range(n), rng.randint(2, 4))))
    return {f for f in range(1 << n) if all(m & f != m for m in missing)}


def main():
    rng = random.Random(20261227)
    seen, tight_E, worst = {}, 0, {}
    total = int(sys.argv[1]) if len(sys.argv) > 1 else 250
    for step in range(total):
        n = rng.choice((5, 6, 6, 7))
        K = random_complex(n, rng)
        d = reg(K, (1 << n) - 1)
        seen[d] = seen.get(d, 0) + 1
        for Y in range(1, 1 << n):
            E, U = family_E(K, n, Y)
            if not E:
                continue
            r = size(Y)
            value = reg(E, U)
            need(value <= r * (d + 1 - r), ("family E", n, d, r, value))
            tight_E += value == r * (d + 1 - r)
        T = tolerance(K, n, 1)
        value = reg(T, (1 << n) - 1)
        need(value <= (d + 3) ** 2 // 4 - 1, ("tolerance one", n, d, value))
        worst[d] = max(worst.get(d, 0), value)
    print("random complexes:", total, "by Leray number:", dict(sorted(seen.items())))
    print("families E_Y attaining the bound:", tight_E)
    print("largest L(T_1(K)) seen:", dict(sorted(worst.items())))

    # The complexes of Section 5: Y is a clique, every y has p = d+2-r leaves.
    for d, r in ((0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2),
                 (3, 3), (3, 4)):
        p = d + 2 - r
        n = r * (p + 1)
        full = (1 << n) - 1
        edges = [1 << a | 1 << b for a in range(r) for b in range(a)]
        edges += [1 << a | 1 << (r + a * p + j) for a in range(r) for j in range(p)]
        K = closure([full & ~e for e in edges])
        need(reg(K, full) == d, ("Section 5, Leray number of K", d, r))
        T = tolerance(K, n, 1)
        need(len(T) == full and full not in T, ("Section 5, T_1(K)", d, r))
        need(reg(T, full) == r * (d + 3 - r) - 1, ("Section 5, L(T_1(K))", d, r))
        Y = (1 << r) - 1
        E, U = family_E(K, n, Y)
        need(Y not in K and reg(E, U) == r * (d + 1 - r), ("Section 5, R", d, r))
    print("Section 5 complexes confirmed for d = 0, 1, 2, 3 and all r")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
