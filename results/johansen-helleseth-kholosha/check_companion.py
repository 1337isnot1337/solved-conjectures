#!/usr/bin/env python3
"""Check the projective lift multiplicities, both sums and odd-degree frequencies."""

from collections import Counter
from math import gcd

from check import field


def walsh(values):
    """Unnormalized Walsh transform, in place."""
    step = 1
    while step < len(values):
        for i in range(0, len(values), 2 * step):
            for j in range(i, i + step):
                a, b = values[j], values[j + step]
                values[j], values[j + step] = a + b, a - b
        step *= 2


def check(n, modulus):
    size = 1 << n
    order = size - 1
    powers, mul = field(n, modulus)
    log = {x: i for i, x in enumerate(powers[:order])}
    inv = [0] + [powers[order - log[x]] for x in range(1, size)]
    square = [mul(x, x) for x in range(size)]
    sign = []
    for x in range(size):
        t = 0
        for _ in range(n):
            t = x ^ square[t]
        assert t in (0, 1)
        sign.append(1 - 2 * t)

    kloosterman = sum(sign[x ^ inv[x]] for x in range(1, size))
    gold = sum(sign[mul(x, square[x]) ^ inv[x]] for x in range(1, size))
    cubic = sum(sign[mul(x, square[x]) ^ x] for x in range(size))
    if n % 2:
        amplitude = 1 << ((n + 1) // 2)
        a = size + 1 + 3 * gold - 2 * kloosterman - 2 * cubic
        assert a % 48 == 0
        delta = amplitude // 4 if n % 3 == 0 else 0
        expected = Counter({0: size // 2 - 1 + a // 16})
        for j in (-1, 1):
            expected[j * amplitude] = (size // 2 - a // 12
                                        + j * (amplitude // 2 - 2 * delta)) // 2
            expected[j * 2 * amplitude] = (a // 48 + j * delta) // 2

    scalar_cases = 0
    for k in range(1, n):
        if gcd(n, k) != 1:
            continue
        sigma = [0] + [powers[(log[x] << k) % order] for x in range(1, size)]
        lifts = Counter()
        rational = 1
        for v in range(2, size):
            w = sigma[v]
            e = v ^ w
            value = mul(mul(w, w ^ 1), inv[mul(e, sigma[e])])
            rational += sign[value]
            # This is b_1. Reindexing by one rotates all the matrices.
            lifts[value] += 1
        assert rational == kloosterman
        assert sum(sign[mul(x, sigma[x]) ^ inv[x]] for x in range(1, size)) == gold
        for start in range(1, size):
            h, j, l, p = 1, 0, 0, 1
            b = start
            for _ in range(n):
                h, j, l, p = h ^ mul(b, l), j ^ mul(b, p), h, j
                b = sigma[b]
            assert b == start and mul(h, p) ^ mul(j, l) == 1
            scalar = h == p and j == l == 0
            scalar_cases += scalar
            involution = h == p and not scalar
            assert lifts[start] == (2 if involution == bool(n % 2) else 0)
        if n % 2:
            values = [0] * size
            for x in range(size):
                values[mul(x, sigma[x])] = sign[mul(x, sigma[sigma[x]])]
            assert all(values)
            walsh(values)
            assert values[0] == 0 and Counter(values[1:]) == expected
    print(f"n={n}: all generators passed, {scalar_cases} scalar cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for case in [(3, 11), (4, 19), (5, 37), (6, 67), (7, 131), (8, 285),
                 (9, 529), (10, 1033), (11, 2053), (12, 4179), (15, 32771)]:
        check(*case)
