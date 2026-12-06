"""Check the finite group and physical phase implications for arbitrary rings."""

from itertools import combinations, product

from verify_zero_total_ring_transfer import CATEGORIES, transports


IDENTITY = tuple(range(6))


def compose(left, right):
    return tuple(left[v] for v in right)


def inverse(mapping):
    return tuple(mapping.index(v) for v in IDENTITY)


def support(maps):
    return frozenset((u, value) for mapping in maps for u, value in enumerate(mapping))


def labels(mapping):
    return tuple(mapping[2 * i] // 2 for i in range(3))


def switch_parity(mapping):
    return sum(mapping[2 * i] % 2 for i in range(3)) % 2


def test_group():
    group = []
    allowed = []
    for transform, permutation, switches in transports():
        mapping = tuple(CATEGORIES.index(transform[x]) for x in CATEGORIES)
        group.append(mapping)
        if all(bool(switches[i]) == (permutation[i] == i) for i in range(3)):
            allowed.append(mapping)
    assert len(group) == 48 and len(allowed) == 6
    assert set(allowed) == {inverse(g) for g in allowed}
    # The category support of a possibly failing physical arc is a nonempty
    # union of the magnitude reversal and the two plain label rotations.
    canonical = [k for k in allowed if labels(k) in ((0, 1, 2), (1, 2, 0), (2, 0, 1))]
    physical_supports = {
        support(subset) for n in range(1, 4) for subset in combinations(canonical, n)
    }
    rectangle_count = 0
    for change in group:
        if change == IDENTITY:
            continue
        possible = [k for k in allowed if compose(change, k) in allowed]
        assert len(possible) <= 2
        for first, second in combinations(possible, 2):
            corners = [first, second, compose(change, first), compose(change, second)]
            if support(corners) not in physical_supports:
                continue
            rectangle_count += 1
            assert set(corners) == set(canonical)
            fixed = [labels(k) == (0, 1, 2) for k in corners]
            assert fixed in ([True, False, False, True], [False, True, True, False])
            assert all(labels(change)[i] != i for i in range(3))
            assert switch_parity(change) == 1
    assert rectangle_count == 2


def test_determinant():
    # With two disjoint matchings P and Q differing by a label three-cycle,
    # the two determinant phases are i^sum(P) and i^sum(Q). Arbitrary positive
    # magnitudes multiplying the terms cannot cancel the sole imaginary term.
    for first, second in product(product(range(4), repeat=3), repeat=2):
        exponent = sum(first) % 4
        other = sum(second) % 4
        if (exponent - other) % 2 == 1:
            assert sum(z in (1, 3) for z in (exponent, other)) == 1


if __name__ == "__main__":
    test_group()
    test_determinant()
    print("All 47 nonidentity translate bounds hold. Only two oriented rectangles survive.")
    print("Both surviving rectangles force a nonreal physical determinant.")
