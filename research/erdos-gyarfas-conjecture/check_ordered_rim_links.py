"""Finite checks for ORDERED-RIM-LINKS.md. No external dependencies."""

from itertools import combinations, permutations, product
from math import gcd


def through(length, left, right):
    """Arc totals for two paths, by trying the two consecutive pairings."""
    feet = sorted(left + right)
    for _ in range(2):
        if all((a in left) != (b in left) for a, b in zip(feet[::2], feet[1::2])):
            yield sum((b - a) % length for a, b in zip(feet[::2], feet[1::2]))
        feet = feet[1:] + feet[:1]


def interlacing():
    # A modulus must annihilate all entry differences and all mixed differences.
    total = failures = 0
    for q in range(4, 11):
        for word in product(range(3), repeat=q):  # 0 untagged, 1 left, 2 right
            feet = [i for i, t in enumerate(word) if t]
            gaps = [(i, j) for i, j in zip(feet, feet[1:] + feet[:1])]
            changes = sum(word[i] != word[j] for i, j in gaps)
            if changes < 4:
                continue
            total += 1
            rows, cols = [list(combinations([i for i in feet if word[i] == t], 2))
                          for t in (1, 2)]
            costs = {(r, c): list(through(q, r, c)) for r in rows for c in cols}
            differences = {a - b for values in costs.values() for a in values for b in values}
            assert 8 * len(differences) >= len(feet) - 4
            d = gcd(*differences)
            for (r, c), values in costs.items():
                d = gcd(d, values[0] + costs[rows[0], cols[0]][0]
                        - costs[r, cols[0]][0] - costs[rows[0], c][0])
            if d in (1, 2):
                continue
            failures += 1
            assert word.count(0) >= len(feet) - 4
            for i, j in gaps:
                if word[i] == word[j] or changes >= 6:
                    assert d and 2 * ((j - i) % q) % d == 0
    return total, failures


def path_pairs(order):
    """Trace the four links after connecting the two interior sites on each rail."""
    # Vertices 0..3 are one side, 4..7 the other. 8..11 are exterior terminals.
    adj = [set() for _ in range(12)]
    for u, v in [(i, 4 + order[i]) for i in range(4)] + [
            (8, 0), (1, 2), (3, 9), (10, 4), (5, 6), (7, 11)]:
        adj[u].add(v)
        adj[v].add(u)
    seen = set()
    for start in (8, 9):
        prev, u = None, start
        while u not in seen:
            seen.add(u)
            onward = adj[u] - {prev}
            if not onward:
                break
            prev, u = u, onward.pop()
        if u not in (10, 11):
            return False
    return len(seen) == 12


def matchings():
    valid = {order for order in permutations(range(4)) if path_pairs(order)}
    for order in permutations(range(4)):
        assert (order in valid) == (len({1, 2} & set(order[1:3])) == 1)
    def witness(perm, indices):
        values = [perm[i] for i in indices]
        return tuple(sorted(values).index(y) for y in values) in valid

    counts = []
    for n in range(5, 9):
        total = 0
        for perm in permutations(range(n)):
            monotone = list(perm) in (sorted(perm), sorted(perm, reverse=True))
            assert any(witness(perm, q) for q in combinations(range(n), 4)) != monotone
            total += 1
        counts.append(total)
    return len(valid), counts


def separated():
    # Vary gaps as well as the permutation, and use actual disjoint arc costs.
    def savings(coords):
        a, b, c, d = sorted(coords)
        return (b - a) + (d - c)

    total = congruent = 0
    n = 5
    sites = [(0,) + t for t in combinations(range(1, 8), n - 1)]
    for x in sites:
        for support in sites:
            for y in permutations(support):
                total += 1
                distances = {abs(x[i] - x[j]) + abs(y[i] - y[j])
                             for i, j in combinations(range(n), 2)}
                if gcd(*(a - min(distances) for a in distances)) in (1, 2):
                    continue
                assert gcd(*distances) != 1
                through_costs = {2 - a for a in distances}
                for selected in combinations(range(n), 4):
                    ys = [y[i] for i in selected]
                    if not path_pairs(tuple(sorted(ys).index(v) for v in ys)):
                        continue
                    # Common span and the fixed far-side arcs cancel in differences.
                    through_costs.add(4 - savings(x[i] for i in selected) - savings(ys))
                if gcd(*(a - min(through_costs) for a in through_costs)) in (1, 2):
                    continue
                congruent += 1
                assert y in (support, support[::-1])
                if 6 not in distances:
                    assert x[-1] + support[-1] - 2 * (n - 1) >= 2 * n - 3
    return total, congruent


def mixed():
    # An interlacing face with two fixed X, five Y on each arc, against
    # a separated run. Test actual through costs rather than residue equations.
    q = 24
    left = (0, 12)
    right = (1, 3, 5, 7, 9, 13, 15, 17, 19, 21)
    pairs = list(combinations(range(10), 2))
    costs = {(i, j): list(through(q, left, (right[i], right[j]))) for i, j in pairs}
    total = failed = 0
    for group in combinations(range(10), 5):
        order = group + tuple(i for i in range(10) if i not in group)
        for widths in product((1, 2), repeat=9):
            positions = [0]
            for w in widths:
                positions.append(positions[-1] + w)
            z = [positions[i] for i in order]
            total += 1
            d, base = 0, costs[0, 1][0] - abs(z[0] - z[1])
            for i, j in pairs:
                for value in costs[i, j]:
                    d = gcd(d, value - abs(z[i] - z[j]) - base)
                if d in (1, 2):
                    break
            else:
                failed += 1
                assert sum(widths) - 9 >= 8
    return total, failed


def spare_rim():
    # Extra unmarked sites can be suppressed for the count. A through arc
    # from X to Y is usable if one further X and Y remain outside it.
    total = 0
    for n in range(9, 13):
        for left_size in range(3, n - 5):
            for left in combinations(range(n), left_size):
                rest = [i for i in range(n) if i not in left]
                for right_size in range(3, n - left_size - 2):
                    for right in combinations(rest, right_size):
                        total += 1
                        marked = set(rest) - set(right)

                        def enough(a, b):
                            inside = {i % n for i in range(a + 1, a + (b - a) % n)}
                            outside = set(range(n)) - inside - {a, b}
                            return (2 * len(inside & marked) >= len(marked)
                                    and outside.intersection(left)
                                    and outside.intersection(right))

                        assert any(enough(a, b) or enough(b, a) for a in left for b in right)
    return total


if __name__ == "__main__":
    print("interlacing words and possible obstructions", interlacing())
    print("valid quartets and permutation counts", matchings())
    print("separated supports and obstructions", separated())
    print("mixed supports and obstructions", mixed())
    print("spare rim words", spare_rim())
