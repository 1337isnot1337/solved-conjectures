"""Exact small-case checks for energy.md. No computational premise in the proof."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def check_lattice(a, limit):
    """Compare a direct count with the residue-refinement bound."""
    vectors = []
    for v in product(range(-2 * limit, 2 * limit + 1), repeat=len(a)):
        if sum(x * y for x, y in zip(v, a)) == 0:
            vectors.append((max(map(abs, v)), v))
    basis = {}
    minima = []
    for size, v in sorted(vectors):
        row = list(v)
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in basis:
                basis[i] = row
                minima.append(size)
                break
            b = basis[i]
            row[:] = [b[i] * y - x * z for y, z in zip(row, b)]

    points = [v for size, v in vectors if size <= limit]
    modulus = 1
    while modulus <= 2 * limit:
        ranks = sum(size * modulus <= 2 * limit for size in minima)
        children = {}
        for v in points:
            parent = tuple(x % modulus for x in v)
            child = tuple(x % (2 * modulus) for x in v)
            children.setdefault(parent, set()).add(child)
        assert max(map(len, children.values())) <= 2**ranks
        modulus *= 2
    assert len(points) * prod(minima) <= (4 * limit) ** len(minima)


def main():
    assert 2 * F(22, 7) * F(11, 4) * (16 + F(1, 12)) < 17**2
    assert 17**39 < 2**160
    assert F(39, 10) < 4 and (F(39, 10) - 1) / 15 > F(19, 100)
    for r in range(1, 32):
        if r <= 16:
            saving = 0
        elif r <= 21:
            assert 32 - r < r
            saving = F(1, 2)
        else:
            assert 2 * (32 - r) < r
            saving = 1
        assert r - 15 * saving <= 16
    count = 0
    for length in (2, 3, 4):
        for a in combinations_with_replacement(range(1, 6), length):
            for limit in (1, 2, 3):
                check_lattice(a, limit)
                count += 1
    print(f"Checked entropy bounds, all 31 ranks and {count} lattice cases.")


if __name__ == "__main__":
    main()
