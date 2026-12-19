"""Finite exact sanity checks for the sparse-binary barrier construction.

The proposition itself uses an infinite independent-choice proof.
This script checks its finite mechanism on reproducible seeded samples.
"""

from itertools import product
from random import Random


def even_or_odd_binary_positions(n):
    even = int("01" * (n.bit_length() // 2 + 1), 2)
    odd = even << 1
    return (n & even) == 0 or (n & odd) == 0


def construction(n, seed):
    rng = Random(seed)
    basis = {4 * b + r for b in range(n // 4 + 1)
             if even_or_odd_binary_positions(b)
             for r in (1, 2, 3) if 4 * b + r <= n}
    marked = set()
    for j in range(8, n.bit_length()):
        width = 16 * (j + 1)
        for u in range(1 << j, (1 << (j + 1)) - width + 1, width):
            left = rng.choice((u, u + 4))
            if left <= n:
                assert left % 4 == 0
                marked.add(left)
    assert not basis.intersection(marked)
    return basis, marked


def longest_repeat(s):
    # Exact suffix-array doubling followed by Kasai's LCP scan.
    n = len(s)
    if n <= 1:
        return 0
    order = list(range(n))
    ranks = list(s.encode())
    span = 1
    while span < n:
        extended = ranks + [-1] * span
        order.sort(key=lambda i: (ranks[i], extended[i + span]))
        updated = [0] * n
        for a, b in zip(order, order[1:]):
            unequal = (ranks[a], extended[a + span]) != (
                ranks[b], extended[b + span])
            updated[b] = updated[a] + unequal
        ranks = updated
        if ranks[order[-1]] == n - 1:
            break
        span *= 2
    best = common = 0
    for i, r in enumerate(ranks):
        if not r:
            common = 0
            continue
        j = order[r - 1]
        while (i + common < n and j + common < n
               and s[i + common] == s[j + common]):
            common += 1
        best = max(best, common)
        common = max(0, common - 1)
    return best


def run():
    for n in range(1, 10):
        for bits in product('01', repeat=n):
            w = ''.join(bits)
            brute = 0
            for ell in range(1, n):
                words = [w[i:i+ell] for i in range(n-ell+1)]
                if len(words) > len(set(words)):
                    brute = ell
            assert brute == longest_repeat(w)
    for n in (8192, 32768, 131072):
        basis, _ = construction(n, 0)
        mask = sum(1 << b for b in basis)
        sums = 0
        for b in basis:
            sums |= mask << b
        assert sums & ((1 << (n + 1)) - 4) == (1 << (n + 1)) - 4
        row = []
        for seed in range(4):
            sample_basis, marked = construction(n, seed)
            assert sample_basis == basis
            A = sorted(basis | marked)
            s = ''.join('1' if i in basis or i in marked else '0'
                        for i in range(1, n + 1))
            row.append((len(A), max(b-a for a, b in zip(A, A[1:])),
                        longest_repeat(s)))
        print(n, len(basis), row)


if __name__ == "__main__":
    run()
