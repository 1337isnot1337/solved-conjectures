"""Finite checks for the odd-uniformity overlap argument. Python standard library."""

from collections import Counter
from itertools import combinations, product
from math import comb


def check_maps(d, width):
    """Enumerate all source and target links on these parts, allowing collisions."""
    edges = list(product(range(width), repeat=d))
    targets = list(product(range(2), repeat=d))
    maps = list(product(range(2), repeat=d * width))
    n_maps = len(maps)
    # For each target link, collect inverse images as masks on source edges.
    preimages = [Counter() for _ in range(1 << len(targets))]
    for f in maps:
        fibers = [0] * len(targets)
        for j, edge in enumerate(edges):
            image = tuple(f[i * width + x] for i, x in enumerate(edge))
            fibers[targets.index(image)] |= 1 << j
        for target in range(1, len(preimages)):
            mask = sum(bits for j, bits in enumerate(fibers) if target >> j & 1)
            preimages[target][mask] += 1

    disjoint = [
        sum(1 << j for j, e in enumerate(edges) if all(u != v for u, v in zip(e, edge)))
        for edge in edges
    ]
    full = (1 << len(edges)) - 1
    free = [full] * (full + 1)
    for mask in range(1, full + 1):
        bit = mask & -mask
        free[mask] = free[mask - bit] & disjoint[bit.bit_length() - 1]

    tests = 0
    for source in range(1, full + 1):
        for target in range(1, len(preimages)):
            count = [0] * (len(edges) + 1)
            outgoing = [0] * len(count)
            v = target.bit_count()
            for mask, multiplicity in preimages[target].items():
                hits = mask & source
                i = hits.bit_count()
                count[i] += multiplicity
                outgoing[i] += multiplicity * v * (free[hits] & source).bit_count()
            tail = 0
            for i in reversed(range(len(count))):
                # Reset a disjoint edge to any target edge. Reverse by specifying
                # one new hit and the previous images on that edge.
                assert outgoing[i] <= (2**d) * tail
                tail += i * count[i]
            assert (2**d) * tail == n_maps * source.bit_count() * v
            tests += 1
    print(f"d={d}: {tests} link pairs, all {n_maps} maps per pair")


def check_blocks(d, prime):
    """Check the block construction and the unique block containing each d-set."""
    blocks = []
    owners = set()
    edges = set()
    for a in product(range(prime), repeat=d):
        block = tuple(
            (x, sum(c * x**i for i, c in enumerate(a)) % prime)
            for x in range(prime)
        )
        for kernel in combinations(block, d):
            assert kernel not in owners
            owners.add(kernel)
        blocks.append(block)
        edges.update(combinations(block, 2 * d + 1))
    assert len(owners) == len(blocks) * comb(prime, d)
    assert len(edges) == prime**d * comb(prime, 2 * d + 1)
    print(f"d={d}: {len(blocks)} blocks, {len(edges)} edges, {len(owners)} distinct d-sets")


if __name__ == "__main__":
    check_maps(2, 3)
    check_maps(3, 2)
    check_blocks(2, 7)
    check_blocks(2, 11)
    check_blocks(3, 7)
