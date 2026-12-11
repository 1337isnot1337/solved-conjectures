"""Finite checks for the seven-cycle proof. Standard-library Python 3."""

from itertools import combinations, product


def arithmetic():
    for n in range(5, 5001):
        m = n // 2
        p, q = m - 1 + n % 2, m + 2
        assert p + q == n + 1
        edges = (p * (p - 1) + q * (q - 1)) // 2
        assert edges - (1 - n % 2) == n * n // 4 + 1
        assert 4 * q * (q - 1) <= n * n + 8 * n
    # Scale all fractions by h. Test the charge estimates including equality.
    h = 400
    for a, b in product(range(h // 2 + 1), repeat=2):
        delta = h // 2 - abs(a - b)
        assert 2 * (4 * a * b + h * (h // 2 - a - b)) >= h * delta
        assert abs(h // 2 - a - b) <= delta
        assert (h // 2 - b) * h - b * (h - 2 * b) == 2 * (h // 2 - b)**2
        if a + b >= h // 2:
            assert 16 * ((a + b) * (h // 2) - a * b) >= 3 * h**2
    print("Both parities and 40,401 rational charge/cut cases passed.")


def check_pair(edges, first, second):
    """Search directly for a simple seven-cycle with the two specified edges."""
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    target = frozenset(second)
    assert first[1] in adj[first[0]] and second[1] in adj[second[0]]

    def visit(path, forced):
        if len(path) == 7:
            return path[0] in adj[path[-1]]
        options = adj[path[-1]].difference(path)
        if len(path) in forced:
            options.intersection_update([forced[len(path)]])
        else:
            options.difference_update(target)
        return any(visit(path + (w,), forced) for w in options)

    for i in range(1, 7):
        for u, v in [second, second[::-1]]:
            forced = {i: u, (i + 1) % 7: v}
            if all(forced.get(j, first[j]) == first[j] for j in (0, 1)):
                if visit(first, forced):
                    return
    raise AssertionError((first, second))


def cutoff():
    # Evaluate the exact probabilities at grid points, including ties.
    from fractions import Fraction as F

    grid = [F(i, 80) for i in range(81)]
    for p in grid[40:-1]:
        b = 1 - p

        def cdf(x):
            if not x or x == 1:
                return x
            if x <= F(1, 2):
                return 4 * b**2
            return min(1, b**2 / (x * (1 - x)))

        values = [cdf(x) for x in grid]
        assert sorted(values) == values
        for x in grid:
            assert x * (1 - x) * cdf(1 - x) <= b**2
            assert x * (1 - x * cdf(x)) <= p**2
    print("The two expected loss bounds hold on 3,240 rational cases.")


def templates():
    # Test selected edges in sparse examples of the two cut configurations.
    a, b = list(range(8)), list(range(8, 16))
    cut = list(product(a, b))
    x, y, z = 16, 17, 18
    cases = 0
    for edges, family in (
        (cut + [(x, y)] + list(product([x, y], b[:4])), list(product(a, b[:4]))),
        (cut + list(product([x], a[:4] + b[:4])),
         [(u, v) for u, v in cut if u < 4 or v < 12]),
    ):
        for first, second in combinations(family, 2):
            check_pair(edges, first, second)
            cases += 1

    # Few connectors suffice. Give the exceptional vertices almost
    # disjoint neighborhoods to avoid relying on unintended shortcuts.
    base = list(combinations(a, 2)) + list(combinations(b, 2))
    mixed = base + list(product([x], a[:3] + b[:3]))
    mixed += list(product([z], [0, 6, 7, 14, 15]))
    for targets, seconds in (
        (a[3:6], [(y, 3)]),
        (a[3:6] + b[3:6], [(y, 11)]),
        (b[1:5], [(y, 9), (y, 11)]),
        ([], [(1, 2), (0, 1), (8, 9), (11, 12), (x, 8)]),
    ):
        for second in seconds:
            check_pair(mixed + list(product([y], targets)), (x, 0), second)
            cases += 1

    bridge = base + [(0, 8), (1, 8), (2, 8), (0, 9), (0, 10), (1, 9)]
    bridge += list(product([x], a[:3]))
    for second in [(0, 1), (1, 2), (x, 0), (x, 1), (0, 9), (1, 8), (1, 9)]:
        check_pair(bridge, (0, 8), second)
        cases += 1
    print(f"Found common simple seven-cycles for {cases} edge pairs in test graphs.")


if __name__ == "__main__":
    arithmetic()
    cutoff()
    templates()
