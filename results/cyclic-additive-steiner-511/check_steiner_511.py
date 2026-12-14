#!/usr/bin/env python3
"""Check a cyclic EA(512)-additive 2-(511,7,1) design.

Field: F_512 = F_2[X]/(X^9 + X^4 + 1), with alpha the class of X. Elements are
9-bit integers (bit i is the coefficient of X^i), so field addition is XOR and
(F_512, +) is the elementary abelian group EA(512). The points are the 511
nonzero elements, alpha^e for e mod 511.

Blocks, written as exponent sets:
  * the translates e -> e + t (t mod 511) of 2^j * A for 0 <= j < 9,
  * the translates of 2^j * B for 0 <= j < 3,
  * the 73 cosets of H, the subgroup of order 7 (exponents divisible by 73),
with A = {0,8,439,187,462,230,60} and B = {0,76,97,265,318,500,423}.

Checked: alpha has order 511; the 504 ordered differences of the 12 base
blocks are the residues mod 511 outside H, each once; there are 6205
distinct blocks of 7 points;
every block sums to zero in EA(512); every one of the 130,305 pairs of points
lies in exactly one block; and multiplication by alpha maps the block set to
itself, so the design is cyclic (alpha permutes the 511 points in one cycle).

Usage: python3 check_steiner_511.py
"""

from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor

MODULUS = 0b1000010001  # X^9 + X^4 + 1
A = (0, 8, 439, 187, 462, 230, 60)
B = (0, 76, 97, 265, 318, 500, 423)


def times_x(v):
    v <<= 1
    if v >> 9:
        v ^= MODULUS
    return v


def main():
    power = [1]
    for _ in range(511):
        power.append(times_x(power[-1]))
    assert power[511] == 1 and len(set(power[:511])) == 511, "alpha is not primitive"
    assert 0 not in power[:511]

    def frobenius_orbit(base, size):
        orbit = [frozenset(e * pow(2, j, 511) % 511 for e in base) for j in range(size)]
        return orbit

    base_blocks = frobenius_orbit(A, 9) + frobenius_orbit(B, 3)
    assert all(len(b) == 7 for b in base_blocks)
    H = frozenset(range(0, 511, 73))
    assert len(H) == 7

    # The 12 base blocks form a difference family: their 504 ordered exponent
    # differences are exactly the residues mod 511 outside H, each once.
    differences = Counter((x - y) % 511 for b in base_blocks for x in b for y in b if x != y)
    assert set(differences.values()) == {1} and set(differences) == set(range(511)) - H

    exponent_blocks = {frozenset((e + t) % 511 for e in b) for b in base_blocks for t in range(511)}
    exponent_blocks |= {frozenset((e + t) % 511 for e in H) for t in range(73)}
    assert len(exponent_blocks) == 12 * 511 + 73 == 6205, len(exponent_blocks)

    blocks = [frozenset(power[e] for e in b) for b in exponent_blocks]
    assert all(len(b) == 7 for b in blocks)
    assert all(reduce(xor, b) == 0 for b in blocks), "a block does not sum to zero"

    pairs = Counter(p for b in blocks for p in combinations(sorted(b), 2))
    assert len(pairs) == 511 * 510 // 2 and set(pairs.values()) == {1}, "not a 2-(511,7,1) design"

    block_set = set(blocks)
    log = {power[e]: e for e in range(511)}

    def mul_alpha(v):
        return power[(log[v] + 1) % 511]

    assert {frozenset(mul_alpha(v) for v in b) for b in blocks} == block_set, "not alpha-invariant"
    frob = {frozenset(power[2 * log[v] % 511] for v in b) for b in blocks}
    assert frob == block_set, "not Frobenius-invariant"

    subspaces = sum(1 for b in blocks if all(x ^ y in b for x in b for y in b if x != y))
    print(f"{len(blocks)} blocks of size 7, {len(pairs)} pairs each covered once, all blocks zero-sum")
    print("invariant under multiplication by alpha (order 511) and under squaring")
    print(f"{subspaces} blocks are 3-dimensional subspaces minus zero (the cosets of H)")


if __name__ == "__main__":
    main()
