"""Certify the three-extra Fibonacci bound below half the binary range."""

from collections import Counter
from itertools import product
from random import Random

from binary_blocks import disjoint_shift, fib
from binary_grid_flips import grid_flips


def residue_orbits(scale, extras):
    """Return oriented disjoint extra pairs and their signed binary shifts."""
    offsets = [0]
    for weight in extras:
        offsets += [offset + weight for offset in offsets]
    residues = [offset % scale for offset in offsets]
    if len(set(residues)) != len(offsets):
        raise ValueError("extra subset sums must have distinct residues")
    order = sorted(range(len(offsets)), key=residues.__getitem__)
    edges = Counter((a & ~b, b & ~a) for a, b in zip(order, order[1:] + order[:1]))
    return tuple(
        (a, b, (offsets[b] - offsets[a]) // scale)
        for (a, b), hits in edges.items()
        if hits == 1 << (len(extras) - (a | b).bit_count())
    )


def residue_record_pairs(scale, extras):
    """Find the same directed pairs from signed differences and compatible signs."""
    q = len(extras)
    full = (1 << q) - 1
    all_signs = (1 << (1 << q)) - 1
    positive_signs = [
        sum(1 << sign for sign in range(1 << q) if sign & (1 << i)) for i in range(q)
    ]
    differences = [(0, 0, 0, all_signs)]
    for i, weight in enumerate(extras):
        bit = 1 << i
        positive = positive_signs[i]
        negative = all_signs ^ positive
        keep = differences[:]
        differences.extend((value + weight, a, b | bit, signs & positive)
                           for value, a, b, signs in keep)
        differences.extend((value - weight, a | bit, b, signs & negative)
                           for value, a, b, signs in keep)

    claimed = 0
    accepted = set()
    for gap, a, b, signs in sorted((value % scale, a, b, signs)
                                  for value, a, b, signs in differences if a | b):
        if gap == 0:
            raise ValueError("extra subset sums must have distinct residues")
        if not claimed & signs:
            accepted.add((a, b))
        claimed |= signs
    assert claimed == all_signs and full
    return accepted


def check_fractional_chambers():
    # Every strict chamber has a sample on this mesh by the determinant argument.
    patterns = set()
    maximum_at_one_binary_weight = 0
    for extras in product(range(1, 48), repeat=3):
        try:
            arcs = residue_orbits(48, extras)
        except ValueError:
            continue
        if sum(extras) < 48:
            maximum_at_one_binary_weight = max(
                maximum_at_one_binary_weight,
                sum(disjoint_shift(1, shift) for _, _, shift in arcs),
            )
        patterns.add(tuple(sorted(arcs)))
    for arcs in patterns:
        assert len(arcs) <= 5
        if len(arcs) == 5:
            for integer_part_parities in range(8):
                odd = sum(
                    (shift + ((a | b) & integer_part_parities).bit_count()) % 2
                    for a, b, shift in arcs
                )
                assert odd <= 3
    assert maximum_at_one_binary_weight == 4
    return Counter(map(len, patterns))


def compare_with_grids(samples=6000):
    rng = Random(14988)
    checked = 0
    scale = 32
    for _ in range(samples):
        m = rng.randrange(1, 13)
        limit = scale * (1 << m) // 2
        extras = tuple(rng.randint(1, limit // 3) for _ in range(3))
        if sum(extras) >= limit:
            continue
        try:
            arcs = residue_orbits(scale, extras)
        except ValueError:
            continue
        expected = sum(disjoint_shift(m, shift) for _, _, shift in arcs)
        actual = grid_flips(m, scale, extras)
        assert actual == expected, (m, extras, actual, expected)
        assert actual <= fib(m + 4)
        checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run the certificate with assertions enabled")
    patterns = check_fractional_chambers()
    print(f"Checked {sum(patterns.values())} fractional patterns: {dict(sorted(patterns.items()))}")
    print(f"Compared {compare_with_grids()} tie-free orders with the grid checker")
