"""Finite checks for the cyclic sumset construction. Python 3, no dependencies."""

from itertools import combinations_with_replacement
from math import comb, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def output(p, word, t):
    m = len(word)
    cut = word[t:] + word[:t]
    B = {i for i, value in enumerate(cut) if value}
    A = B | {m + t, 2 * m + t}
    D = {(a + b) % p for a, b in combinations_with_replacement(A, 2)}
    return B, D


def all_words():
    count = 0
    for p in (23, 29, 31, 37, 41, 43):
        m, s = divmod(p, 3)
        for mask in range(1 << m):
            bits = [(mask >> i) & 1 for i in range(m)]
            for t in range(s + 2, (m + 1) // 2):
                B, D = output(p, bits, t)
                # Include the possible extra double of m+t, even for a zero bit.
                actual = {i for i in range(m) if 2 * m + i in D}
                assert actual == {i for i, bit in enumerate(bits) if bit} | {2 * t}
                for z in range(1, t - s):
                    expected = bits[s + z] or any(z - a in B for a in B)
                    assert (z in D) == bool(expected)
                count += 1
    print(f"Direct sumsets checked for {count} word and cut combinations.")


def many_cuts():
    # A compact example with an explicit trial for each requested subset.
    p = 3457
    assert prime(p)
    m, s = divmod(p, 3)
    L = 4
    h = max(range(L + 1), key=lambda k: comb(L, k) * 2**k)
    Z = list(range(L, L + h))
    word = [1] * m
    word[0] = word[-1] = 0
    for z in Z:
        word[s + z] = 0
    trials = {}
    for mask in range(1 << h):
        t = (m + 4) // 5 + 2 * L * mask
        assert 4 * t <= m
        word[t : t + L] = [1] + [0] * (L - 1)
        trials[t] = set()
        for j, z in enumerate(Z):
            word[t + z] = (mask >> j) & 1
            if word[t + z]:
                trials[t].add(z)

    seen = set()
    for t, W in trials.items():
        assert word[2 * t] == 1
        _, D = output(p, word, t)
        assert [int(2 * m + i in D) for i in range(m)] == word
        assert D.intersection(Z) == W
        seen.add(frozenset(D))
    assert len(seen) == len(trials)
    print(f"One word gave {len(seen)} distinct sumsets modulo {p}.")


def directions():
    checked = 0
    for p in range(101, 252):
        if not prime(p):
            continue
        r = p // 3
        for d in range(2, p - 1):
            # Intersection of a fixed progression and every shift of [0,r).
            progression = {i * d % p for i in range(r)}
            overlap = len(progression.intersection(range(r)))
            for a in range(p):
                assert 10 * overlap <= 9 * r
                overlap += ((a + r) % p in progression) - (a in progression)
                checked += 1
    print(f"Checked {checked} nonparallel progression overlaps.")


if __name__ == "__main__":
    all_words()
    many_cuts()
    directions()
