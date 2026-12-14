#!/usr/bin/env python3
"""Checks for the signed three-stamp range when h = 60k - 1.

For a finite set A of integers, l_h(A) is the largest R with [0, R] inside the
h-fold sumset hA (sums of exactly h elements, repetition allowed). M(h) is the
largest l_h(A) over three-element sets A with a negative element. Write
A = {-q, x - q, y - q} with q > 0 and 0 < x < y.

1. The interval criterion: for small h and all small triples, l_h(A) computed
   directly from the sumset agrees with the criterion of PROOF.md. When
   l_h(A) >= h + 1 it equals U - hq, gcd(x, y) = 1 and P <= hq, where
   P = (x - 1)(y - 1) and U = hy - (y - x - 1)(y - 1).
2. The classification: for h = 60k - 1 the criterion gives M(h) and every
   maximizing set. k = 1..14 are searched over all x < y <= h + 1; for
   k = 22, 77 and 154 the search uses |y - (30k + 1)| <= 3, which suffices
   because U - P = N - d^2 with d = y - (30k + 1) (checked for every pair).
3. The extremal sets for h = 59, 419 and 839 are checked directly from
   their sumsets.

Usage: python3 check_signed_stamps.py
"""

from math import gcd


def direct_range(h, a):
    """l_h(A) for a three-element set, from the sumset, or -1 when 0 is not a sum.

    A sum of exactly h elements of {a0 < a1 < a2} uses a1 s times, a2 t times
    and a0 the remaining h - s - t times, so hA is the set below.
    """
    a0, a1, a2 = sorted(a)
    sums = {h * a0 + s * (a1 - a0) + t * (a2 - a0) for s in range(h + 1) for t in range(h + 1 - s)}
    if 0 not in sums:
        return -1
    r = 0
    while r + 1 in sums:
        r += 1
    return r


def criterion(h, q, x, y):
    """Range predicted by the interval criterion, or None if the criterion fails."""
    p = (x - 1) * (y - 1)
    u = h * y - (y - x - 1) * (y - 1)
    if gcd(x, y) != 1 or p > h * q or u - h * q < 0:
        return None
    return u - h * q


def check_criterion():
    count = 0
    for h in range(2, 9):
        for y in range(2, h + 5):
            for x in range(1, y):
                for q in range(1, 3 * h + 3):
                    actual = direct_range(h, (-q, x - q, y - q))
                    predicted = criterion(h, q, x, y)
                    if predicted is not None:
                        assert actual >= predicted, (h, q, x, y)
                    if actual >= h + 1:
                        assert predicted == actual, (h, q, x, y, actual, predicted)
                    count += 1
    print(f"criterion: agrees with the direct sumset on {count} triples with 2 <= h <= 8")


def expected(k):
    n = 900 * k * k + 60 * k - 1  # (h^2 + 6h + 1) / 4 for h = 60k - 1
    if k % 7:
        return n - 4, {(-3, 4, 30 * k - 3)}
    sets = {(-10 * k, 10 * k + 2, 20 * k - 1)}
    if k % 11:
        sets.add((-5, 6, 30 * k - 5))
    return n - 6, sets


def classify(k, full):
    h = 60 * k - 1
    n = (h * h + 6 * h + 1) // 4
    centre = 30 * k + 1
    ys = range(2, h + 2) if full else range(centre - 3, centre + 4)
    best, arg = -1, set()
    for y in ys:
        d = y - centre
        for x in range(1, y):
            p = (x - 1) * (y - 1)
            u = h * y - (y - x - 1) * (y - 1)
            assert u - p == n - d * d
            if gcd(x, y) != 1:
                continue
            q = max(1, -(-p // h))  # least admissible q; larger q only lowers U - hq
            r = u - h * q
            if r > best:
                best, arg = r, set()
            if r == best:
                arg.add((-q, x - q, y - q))
    # Outside the searched band every pair has U - P <= N - 16 < N - 6.
    return best, arg


def main():
    check_criterion()
    for k in list(range(1, 15)) + [22, 77, 154]:
        full = k <= 14
        best, arg = classify(k, full)
        want, sets = expected(k)
        assert best == want and arg == sets, (k, best, arg, want, sets)
        print(f"h = {60 * k - 1}: M(h) = N - {900 * k * k + 60 * k - 1 - best}, extremal sets {sorted(arg)}"
              + ("" if full else " (band search)"))
    for k in (1, 7, 14):
        h = 60 * k - 1
        want, sets = expected(k)
        for a in sets:
            assert direct_range(h, a) == want, (h, a)
        print(f"h = {h}: direct sumsets confirm range {want} for {sorted(sets)}")


if __name__ == "__main__":
    main()
