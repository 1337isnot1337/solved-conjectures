"""Check exact currents in a quintic cell by a finite-state cycle-square sweep."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


UNITS = (1, 2)
STATES = tuple(product(UNITS, repeat=3))


def make_cell(degree):
    k = next(k for k in (12, 13, 14) if (degree + 2 * k) % 3 == 0)
    n = degree + 2 * k
    shift = 4 if k % 3 == 0 else 0
    matching = [(i, k + (i + shift) % k) for i in range(k)]
    square = {tuple(sorted((i, (i + step) % n))) for i in range(n) for step in (1, 2)}
    assert len(square) == 2 * n
    assert not square.intersection(matching)
    assert len({v for e in matching for v in e}) == 2 * k
    counts = Counter(tuple(sorted((u % 3, v % 3))) for u, v in matching)
    assert set(counts) == {(0, 1), (0, 2), (1, 2)} and min(counts.values()) >= 4
    return n, matching


@lru_cache(maxsize=None)
def step(state, demand):
    prev_one, old_two, prev_two = state
    return [(one, prev_two, two) for one, two in product(UNITS, repeat=2)
            if (one + two - prev_one - old_two) % 3 == demand]


def square_can_fill(demands):
    # State tracks the preceding length-one current and the two still-live
    # length-two currents. Repeating the initial state imposes cyclic closure.
    for initial in STATES:
        possible = {initial}
        for value in demands:
            possible = {target for state in possible for target in step(state, value)}
            if not possible:
                break
        if initial in possible:
            return True
    return False


def check_rows(degree, seed, cell=None):
    n, matching = cell or make_cell(degree)
    rng = Random(seed)
    demands = [[0] * n] + [[rng.randrange(3) for _ in range(n)] for _ in range(3)]
    attained = 0
    tested = 0
    for demand in demands:
        for ports in product(UNITS, repeat=degree):
            tested += 1
            target = demand.copy()
            for i, value in enumerate(ports, n - degree):
                target[i] = (target[i] - value) % 3
            for u, v in matching[:-1]:
                value = rng.choice(UNITS)
                target[u] = (target[u] - value) % 3
                target[v] = (target[v] + value) % 3
            u, v = matching[-1]
            supported = False
            for sign in UNITS:
                revised = target.copy()
                revised[u] = (target[u] - sign) % 3
                revised[v] = (target[v] + sign) % 3
                if square_can_fill(revised):
                    supported = True
                    break
            assert supported == (sum(ports) % 3 == sum(demand) % 3)
            attained += supported
    return tested, attained


def check_cuts(n):
    checked = 0
    # With at least six changes in shore membership the width already exceeds
    # five. Encode each possible remaining cut by its changed cycle edges.
    for changes in (2, 4):
        for positions in combinations(range(n), changes):
            breaks = set(positions)
            distance_two = len(breaks.symmetric_difference({(i + 1) % n for i in breaks}))
            width = changes + distance_two
            if width <= 5:
                assert changes == 2
                assert (positions[1] - positions[0]) % n in (1, n - 1)
                assert width == 4
            checked += 1
    return checked


if __name__ == '__main__':
    for d in range(5, 101):
        make_cell(d)
    results = [check_rows(d, 375 + d) for d in (5, 6, 7)]
    small = (15, [(i, i + 5) for i in range(5)])
    label_edges = [(u % 3, v % 3) for u, v in small[1]]
    ports = Counter(i % 3 for i in range(10, 15))
    for label in range(3):
        assert ports[label] <= 2
        internal_degree = sum(label in edge for edge in label_edges)
        assert ports[label] + internal_degree == 5
    small_result = check_rows(5, 33, small)
    print('Fixed fifteen-site cell (rows tested and attained, cuts):', small_result, check_cuts(15))
    print('Quintic cell degrees and wire geometry checked:', 96)
    print('Native boundary rows tested and attained:', tuple(map(sum, zip(*results))))
    print('Two- and four-change physical cycle-square cuts:',
          sum(check_cuts(n) for n in {make_cell(d)[0] for d in range(5, 9)}))
