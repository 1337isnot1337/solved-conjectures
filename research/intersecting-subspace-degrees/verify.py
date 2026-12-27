#!/usr/bin/env python3
"""Exact checks for the proof in PROOF.md (large point-degrees in intersecting
families of subspaces). Python 3 standard library only.

  A  the two inequalities and the identity used in the proof, for many (q,k,n)
  B  the families G_i over F_2: intersecting, and their exact ordered degrees
  C  Lemma 1, the shape of the cover lines, and (1)-(3), on random maximal
     intersecting families of 3-spaces in F_2^6 and F_2^7 (n >= 2k is enough)

The checks illustrate the proof. The proof does not depend on them.
"""
import random
import sys


def gauss(a, b, q):
    if b < 0 or b > a:
        return 0
    num = den = 1
    for j in range(b):
        num *= q ** (a - j) - 1
        den *= q ** (j + 1) - 1
    assert num % den == 0
    return num // den


def pts(m, q):
    return (q ** m - 1) // (q - 1)


def part_a():
    count = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
        for k in range(2, 13):
            for n in list(range(3 * k, 3 * k + 8)) + [4 * k + 9, 6 * k + 1]:
                T = gauss(n - 2, k - 2, q)
                C3 = gauss(n - 3, k - 3, q)
                assert pts(k, q) ** 2 * C3 <= T                       # Lemma 2
                Q = {i: q ** (k - 1) * gauss(n - i - 1, k - i, q)
                     for i in range(1, k + 1)}
                assert C3 + (q + 1) * (T - C3) == T + Q[2]            # Section 2
                assert all(Q[i] >= Q[i + 1] for i in range(1, k))     # Section 3
                assert all(q * pts(s, q) == pts(s + 1, q) - 1
                           for s in range(1, k + 1))                  # (3)
                count += 1
    return count


def spaces(n, k):
    """All k-subspaces of F_2^n, as (bit set of nonzero vectors)."""
    out = []

    # reduced echelon form: a new pivot must be zero in the earlier rows
    def rec(rows, top):
        if len(rows) == k:
            vecs = [0]
            for r in rows:
                vecs += [v ^ r for v in vecs]
            mask = 0
            for v in vecs[1:]:
                mask |= 1 << v
            out.append(mask)
            return
        for p in range(top - 1, -1, -1):
            if p + 1 < k - len(rows):
                break
            if any(r >> p & 1 for r in rows):
                # clear the pivot column of the earlier rows: such rows are
                # produced by another branch, so skip this one
                continue
            for low in range(1 << p):
                rec(rows + [(1 << p) | low], p)

    rec([], n)
    assert len(out) == len(set(out)) == gauss(n, k, 2)
    return out


def degrees(family, n):
    d = [0] * (1 << n)
    for f in family:
        while f:
            low = f & -f
            d[low.bit_length() - 1] += 1
            f ^= low
    return d


def span(vectors):
    vecs = [0]
    for r in vectors:
        if r not in vecs:
            vecs += [v ^ r for v in vecs]
    mask = 0
    for v in vecs[1:]:
        mask |= 1 << v
    return mask


def join(mask, x):
    out = mask | 1 << x
    m = mask
    while m:
        low = m & -m
        out |= 1 << ((low.bit_length() - 1) ^ x)
        m ^= low
    return out


def part_b(cases):
    rows = []
    for n, k in cases:
        S = spaces(n, k)
        x = 1
        for i in range(2, k + 1):
            Y = span([2 << j for j in range(i)])
            G = [s for s in S if (s >> x & 1 and s & Y)
                 or (not s >> x & 1 and Y & ~join(s, x) == 0)]
            if len(G) <= 4000:
                assert all(G[a] & G[b] for a in range(len(G)) for b in range(a))
            d = sorted(degrees(G, n)[1:], reverse=True)
            T = gauss(n - 2, k - 2, 2)
            Qi = 2 ** (k - 1) * gauss(n - i - 1, k - i, 2)
            assert d[pts(i + 1, 2) - 1] == T + Qi
            rows.append((n, k, i, len(G), T + Qi))
    return rows


def part_c(n, k, rounds, seed):
    rng = random.Random(seed)
    S = spaces(n, k)
    lines = spaces(n, 2)
    T = gauss(n - 2, k - 2, 2)
    seen = {"star": 0, "none": 0, "plane": 0, "point": 0}
    for r in range(rounds):
        # start from a few random members near a random configuration
        cand = S[:]
        F = []
        mode = r % 4
        if mode:
            flag = rng.sample(range(1, 1 << n), 5)
            Z = span(flag[:3])
            if mode == 1:
                cand.sort(key=lambda s: (-(s & Z).bit_count(), rng.random()))
                take = 25
            elif mode == 2:
                x = flag[0]
                Y = span(flag[1:1 + rng.randint(2, k)])
                out = [s for s in S if not s >> x & 1 and Y & ~join(s, x) == 0]
                F = rng.sample(out, min(len(out), rng.randint(1, 6)))
                base = []
                for f in F:
                    if all(f & g for g in base):
                        base.append(f)
                F = base
                cand = [s for s in S if all(s & f for f in F) and s >> x & 1]
                rng.shuffle(cand)
                take = 40
            else:
                rng.shuffle(cand)
                take = 1
        else:
            rng.shuffle(cand)
            take = 3
        for s in cand:
            if take == 0:
                break
            if all(s & f for f in F):
                F.append(s)
                take -= 1
        rest = [s for s in S if all(s & f for f in F)]
        rng.shuffle(rest)
        inF = set(F)
        while rest:                                 # greedy completion
            s = rest.pop()
            if s in inF:
                continue
            inF.add(s)
            rest = [t for t in rest if t & s]
        F = list(inF)
        full = -1
        for f in F:
            full &= f
        d = degrees(F, n)
        if full:
            seen["star"] += 1
            continue
        L = [l for l in lines if all(l & f for f in F)]
        # Lemma 1 for lines
        assert all(a & b for a in L for b in L)
        for l in L[:6]:
            assert all(s in inF for s in S if s & l == l)
        if not L:
            seen["none"] += 1
            continue
        common = -1
        union = 0
        for l in L:
            common &= l
            union |= l
        if not common:
            seen["plane"] += 1
            Z = span([v for v in range(1, 1 << n) if union >> v & 1])
            assert Z.bit_count() == 7
            assert all((f & Z).bit_count() >= 3 for f in F)
            Q2 = 2 ** (k - 1) * gauss(n - 3, k - 2, 2)
            assert all(d[v] <= T + Q2 for v in range(1, 1 << n) if Z >> v & 1)
            continue
        seen["point"] += 1
        x = (common & -common).bit_length() - 1
        W = span([v for v in range(1, 1 << n) if union >> v & 1])
        s_dim = (W.bit_count() + 1).bit_length() - 2           # dim W = s + 1
        assert 1 <= s_dim <= k
        for f in F:
            if not f >> x & 1:
                assert W & ~join(f, x) == 0                       # (1)
        bound = T + 2 ** (k - 1) * gauss(n - 1 - s_dim, k - s_dim, 2)
        assert all(d[v] <= bound for v in range(1, 1 << n) if v != x)     # (2)
        assert 2 * len(L) <= pts(s_dim + 1, 2) - 1                # (3)
    return seen


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C"]
    if "A" in which:
        print("A: inequalities and identity hold for", part_a(), "triples (q,k,n)")
    if "B" in which:
        for row in part_b([(6, 2), (7, 2), (6, 3), (7, 3)]):
            print("B: n=%d k=%d i=%d |G_i|=%d d_[i+1]=%d" % row)
    if "C" in which:
        print("C: n=6 k=3", part_c(6, 3, 200, 1))
        print("C: n=7 k=3", part_c(7, 3, 24, 2))
    print("all checks passed")
