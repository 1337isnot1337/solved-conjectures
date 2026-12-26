"""Finite checks of the two-pair construction and integer budget in PAIRS.md."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_examples.py")))
Graph, turan = tools["Graph"], tools["turan"]


def exact_budget(n, a, b):
    """Floor of (a/b)n log_3 n, using integer powers only."""
    assert n > 1 and 0 < a <= b
    value = n**(a * n)
    lo, hi = 0, value.bit_length()
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if 3**(b * mid) <= value:
            lo = mid
        else:
            hi = mid
    assert 3**(b * lo) <= value < 3**(b * (lo + 1))
    return lo


def budget_split(n, m, budget):
    return divmod(
        budget - turan(n, 4) + turan(n - 4, 4)
        + 14 * m - 6 * m * (m - 1) + 4 * 2**m + 6, m - 1
    )


def check(n, m, a, b):
    budget = exact_budget(n, a, b)
    users, remainder = budget_split(n, m, budget)
    parts = [range(4 + i, n, 4) for i in range(4)]
    if a == b:
        counts = [len(p) - 2 * m - 1 for p in parts[:3]]
        counts.append(users - sum(counts))
    else:
        # Divide the active words evenly, then place the two numerical users.
        counts = [(users - 2 + 3 - i) // 4 + int(i in (0, 2)) for i in range(4)]
    g = Graph(n, 4)
    expected = set(range(4))
    deleted = set()
    for i, j in product([0, 1], [2, 3]):
        g.join(i, j)

    def user(v, pivots, rows, word):
        assert v not in expected
        expected.add(v)
        for z in pivots:
            g.join(v, z)
        for row, label in zip(rows, word, strict=True):
            deleted.add(frozenset((v, row[label])))

    for array, (left, right, x, y) in enumerate([(0, 1, 2, 3), (2, 3, 0, 1)]):
        pair = [left, right]
        rows = [[p[array * m + s] for p in parts] for s in range(m)]
        for s, row in enumerate(rows):
            expected.update(row)
            for z, v in product(pair, row):
                g.join(z, v)
            deleted.add(frozenset((row[left], row[right])))
            for t, other in enumerate(rows):
                if t != s:
                    for j in [left, right, x]:
                        deleted.add(frozenset((row[y], other[j])))
        # The first numerical part uses one vertex for the opposite pair.
        user(parts[x][2 * m], pair, rows, (y,) * m)
        for i, j in [pair, pair[::-1]]:
            first = 2 * m + int(i in (0, 2))
            active = parts[i][first:2 * m + counts[i]]
            words = list(product([j, x, y], repeat=m))
            words.sort(key=lambda w: 0 if j not in w else 1 + m - w.count(j))
            assert 2**m + 1 + 2 * m <= len(active) <= 3**m
            for v, w in zip(active, words[:len(active)], strict=True):
                user(v, [i] if j in w else pair, rows, w)
    assert len(deleted) == 2 * m + 6 * m * (m - 1) + m * users
    for p, other in combinations(parts, 2):
        for v, w in product(p, other):
            if frozenset((v, w)) not in deleted:
                g.join(v, w)

    for i, p in enumerate(parts):
        free = p[2 * m + counts[i]:]
        if a == b and i < 3:
            assert len(free) == 1
            expected.add(free[0])
        else:
            assert len(free) >= 2
    assert len(expected) == 4 + 8 * m + users + 3 * int(a == b)
    assert g.deficit() == budget - remainder
    assert budget_split(n, m, g.deficit() - 1) == (users - 1, m - 2)
    assert budget_split(n, m, g.deficit() + m - 1) == (users + 1, 0)
    # No additions. Check the singles and a common triangle at every nonedge.
    assert g.finish(0, expected) == g.deficit()
    return n * (n - 1) // 2 - turan(n, 4) + g.deficit()


if __name__ == "__main__":
    examples = [
        (n, m, a, b)
        for m, a, b in [(3, 7, 8), (4, 1, 1), (4, 7, 8), (4, 4, 5)]
        for n in range(4 * b * 3**m // a - 3, 4 * b * 3**m // a + 1)
    ]
    print("Two-pair graphs", len(examples), "maximum order", max(row[0] for row in examples),
          "nonedges", sum(check(*row) for row in examples))
    cap = 4 * 3**3 + 2
    for n in [161, 162, 163]:
        h, _ = budget_split(n, 3, exact_budget(n, 7, 8))
        assert h == cap + n - 162
        if h <= cap:
            check(n, 3, 7, 8)
    print("Two-pair capacity", cap, "orders 161-163, graphs at 161 and 162")
