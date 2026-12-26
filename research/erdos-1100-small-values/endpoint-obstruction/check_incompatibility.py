"""Verify the finite input to the primary-fiber incompatibility proof."""

from itertools import combinations

from block_repetition import block_fibers, fiber_statistics, subset_sums

PRIMARY = (1, 2, 3, 4, 5, 7)
SECONDARY = (4, 2, 2, 1, 10, 2)


def mask(*indices):
    return sum(1 << (i - 1) for i in indices)


def eligible(primary):
    sums = subset_sums(primary)
    return {sums[fiber[0]]: {(a, b) for a, b in combinations(fiber, 2) if a & b == 0}
            for fiber in block_fibers(primary)}


def exact_check():
    pairs = eligible(PRIMARY)
    assert {total for total, options in pairs.items() if options} == set(range(3, 12))
    assert pairs[8] == {(mask(3, 5), mask(1, 6))}
    assert pairs[10] == {(mask(1, 4, 5), mask(3, 6))}
    assert subset_sums(PRIMARY)[mask(1, 2, 5)] == 8
    assert subset_sums(PRIMARY)[mask(1, 2, 6)] == 10
    assert subset_sums(PRIMARY)[mask(2, 3, 5)] == 10
    assert fiber_statistics(block_fibers(PRIMARY), SECONDARY)[2] == 9


def repeated_check(repetitions):
    radix = 1 + sum(PRIMARY)
    primary = tuple(radix**j * p for j in range(repetitions) for p in PRIMARY)
    n = len(primary)
    # This tie-break is an ordinary sum of local secondary scores plus
    # a smaller generic perturbation. It is not lexicographic across copies.
    secondary = tuple((1 << n) * SECONDARY[i % len(PRIMARY)] + (1 << i) for i in range(n))
    fibers = block_fibers(primary)
    represented = eligible(primary)
    assert 1 + sum(bool(pairs) for pairs in represented.values()) == 10**repetitions
    assert fiber_statistics(fibers, secondary)[2] == 9**repetitions


if __name__ == "__main__":
    exact_check()
    for r in (1, 2, 3):
        repeated_check(r)
    print("Verified the six-weight certificate and products through three copies")
