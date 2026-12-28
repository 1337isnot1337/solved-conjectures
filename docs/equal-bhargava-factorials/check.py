#!/usr/bin/env python3
"""Exact checks for PROOF.md: the example modulo 3, and the construction for several sets T.

Standard library only. The checks are finite and are not part of the proof."""
import random

if not __debug__:
    raise SystemExit("the checks use assert statements, so run this program without -O")


def val(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def local(X, p, N):
    """v_p(X,n) for n<N from a greedy p-ordering, for a finite list X with at least N elements."""
    cost = {x: 0 for x in X}
    out = []
    for _ in range(N):
        a = min(cost, key=cost.get)
        out.append(cost.pop(a))
        for x in cost:
            cost[x] += val(x - a, p)
    return out


def primes(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p**.5) + 1))]


def example(N):
    """T(E_0) below N, from the residues of E_0 modulo a power of p larger than N."""
    ties = set(range(N))
    for p in primes(N + 1):
        q = p
        while q < N + 1:
            q *= p
        period = q if p == 3 else 3 * q
        Y = [m for m in range(period) if m % 3 != 2]
        s = local(Y, p, N + 1)
        want = [n // 2 + sum(n // 2 // 3**i for i in range(1, 9)) if p == 3
                else sum(n // p**i for i in range(1, 12)) for n in range(N + 1)]
        assert s == want, p
        ties &= {n for n in range(N) if s[n] == s[n + 1]}
    return sorted(ties)


def pattern(T, r, s, rng, size=40):
    """The two sequences of the lemma, with random admissible gaps."""
    e, f, al, be, n, first, turn = [], [], 0, 0, r, True, 0
    while len(e) < size or len(f) < size:
        low = max(al + (e[-1] if e else 0), be + (f[-1] if f else 0))
        v = s if first else low + rng.randint(1, 2)
        first = False
        pair = n in T
        if pair or turn == 0:
            e.append(v - al)
            al = v
        if pair or turn == 1:
            f.append(v - be)
            be = v
        if not pair:
            turn ^= 1
        n += 2 if pair else 1
    assert all(a < b for a, b in zip(e, e[1:])) and all(a < b for a, b in zip(f, f[1:]))
    return e, f


SMALL = primes(3000)


def factor(n):
    """Prime factors below 3000. Larger ones are left out, so those primes are not tested."""
    return {p for p in SMALL if n % p == 0}


def construct(T, J, rng):
    """Run Section 5 until x_{J-1} has been chosen."""
    x = [0, 1]
    act = {p: [2, *pattern(T, 2, 1, rng), 0, 1] for p in (2, 3)}
    for j in range(2, J):
        p = j + 2
        if p in primes(p) and p not in act:
            r = j if j - 1 not in T else j + 1
            act[p] = [r, *pattern(T, r, 1, rng), x[0] % p, x[1] % p]
        R, M = 0, 1
        for p, (r, e, f, A, B) in act.items():
            met = {y % p for y in x}
            if len(met) < r:
                c, m = next(c for c in range(p) if c not in met), p
            else:
                YA = [y for y in x if y % p == A]
                YB = [y for y in x if y % p == B]
                Y, g = (YA, e) if len(YA) <= len(YB) else (YB, f)
                k = g[len(Y) - 1]
                c, m = Y[-1] + p**k, p**(k + 1)
            R += M * ((c - R) * pow(M, -1, m) % m)
            M *= m
        new = R
        for i, y in enumerate(x):
            for p in factor(new - y):
                if p not in act:
                    r = j if j - 1 not in T else j + 1
                    B = next(z % p for z in x if z % p != y % p)
                    act[p] = [r, *pattern(T, r, val(new - y, p), rng), y % p, B]
        x.append(new)
    return x, act


def test(T, J, rng):
    x, act = construct(T, J, rng)
    ties = None
    for p, (r, e, f, A, B) in act.items():
        met = {y % p for y in x}
        assert len(met) <= r
        s = local(x, p, len(x))
        # Values below the next partial sum of either class agree with those of the infinite set.
        a = sum(y % p == A for y in x)
        b = sum(y % p == B for y in x)
        if len(met) < r:
            good = len(met) - 1
        else:
            bound = min(sum(e[:a]), sum(f[:b]))
            good = sum(v < bound for v in s) - 1
        now = {n for n in range(good) if s[n] == s[n + 1]}
        assert {t for t in T if t < good} <= now, (p, T, x)
        if p == 2:
            assert now == {t for t in T if t < good}
            ties = (good, sorted(now))
    return ties, len(act), max(x).bit_length()


if __name__ == "__main__":
    print("T(E_0) below 100:", example(100))
    rng = random.Random(17)
    total = 0
    for T in [{0}, set(range(0, 60, 2)), {0, 2, 5, 7, 10, 12}, {0, 3, 5, 9, 11}, {0, 4, 7}]:
        for J in (4, 6, 8, 10):
            print(sorted(T)[:8], "J =", J, test(T, J, rng), flush=True)
            total += 1
    for _ in range(40):
        T, n = {0}, 2
        while n < 60:
            if rng.random() < .5:
                T.add(n)
                n += 1
            n += 1
        test(T, 7, rng)
        total += 1
    print("constructions checked:", total)
