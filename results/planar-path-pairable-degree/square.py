"""Finite checks for the square-metric proof. Run with assertions enabled."""

from itertools import combinations, combinations_with_replacement, product

# Square corners X, j, B, k are 0, 1, 2, 3 in cyclic order.
positions = dict(P=(0, 0), F=(0, 0), Q=(0, 2), Z=(1, 3),
                 U=(0, 1), V=(0, 3), S=(2, 1), T=(2, 3))
price = dict(P=2, F=0, Q=0, Z=2, U=1, V=1, S=1, T=1)
groups = set(positions)
edges = (['Q' + x for x in positions] + ['F' + x for x in 'ZUVST']
         + ['PS', 'PT'] + [''.join(p) for p in combinations('UVST', 2)])


def distance(i, j):
    return min(abs(i - j), 4 - abs(i - j))


def hall_checks():
    # Each test is a nonnegative linear form on the eight group sizes
    # remaining after the reservation, written as positive and negative sets.
    tests = [(set('QF'), set('Z')), (set('QST'), set('PZ'))]
    for part in ('PF', 'PZU', 'PZV', 'ZS', 'ZT'):
        tests.append((groups - set(part), set(part)))
    tests.append((set(), set()))
    count = 0
    for selected in product((0, 1), repeat=len(positions)):
        left = {x for x, use in zip(positions, selected) if use}
        right = {v for uv in edges for u, v in (uv, uv[::-1]) if u in left}
        # The entire Hall difference dominates one of the tests term by term.
        assert any(all((x in right) - (x in left) >= (x in pos) - (x in neg)
                       for x in positions) for pos, neg in tests), left
        count += 1
    return count


def distance_checks():
    count = 0
    for e, f in edges:
        a, b = positions[e]
        c, d = positions[f]
        costs = [distance(x, y) for x, y in product((a, b), (c, d))]
        ideal = min(costs[0] + costs[3], costs[1] + costs[2])
        assert price[e] + price[f] <= ideal
        if e == f:
            assert e == 'Q'
            continue
        # All nonnegative 2 by 2 tables of total size up to twelve.
        for size in range(1, 13):
            for x, y, z in combinations_with_replacement(range(size + 1), 3):
                table = (x, y - x, z - y, size - z)
                imbalance_e = abs(2 * y - size)
                imbalance_f = abs(2 * (x + z - y) - size)
                required = 2 * sum(k * t for k, t in zip(costs, table))
                loss = distance(a, b) * imbalance_e + distance(c, d) * imbalance_f
                assert required + loss >= size * ideal
                count += 1
    return count


if __name__ == '__main__':
    assert len(set(map(frozenset, edges))) == len(edges) == 21
    print(hall_checks(), 'Hall subsets')
    print(len(edges), 'price comparisons')
    print(distance_checks(), 'terminal tables')
