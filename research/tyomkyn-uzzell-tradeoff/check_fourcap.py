"""Four-part endpoint checks. Assertions enabled, no external dependencies."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_pairs.py")))
Graph, turan, exact_budget, split = (
    tools[key] for key in ("Graph", "turan", "exact_budget", "budget_split")
)


def assignments():
    """Bits 1 and 2 show the chosen contacts in the opposite pivot pair."""
    for a, b, x, y in product(range(2), repeat=4):
        choices = (
            tuple(i for i, seen in enumerate((a, b, x), 1) if seen),
            tuple(i for i, seen in enumerate((b, a, y), 1) if seen),
        )
        cost = 1 - x - y + sum(bool(s & t) for s, t in product(*choices))
        assert cost >= 0
        yield choices, cost


def balance(total, caps):
    """Cap the smallest restricted parts first and balance the rest."""
    sizes = [0] * 4
    for i, j in enumerate(sorted(range(4), key=caps.__getitem__)):
        sizes[j] = min(caps[j], total // (4 - i))
        total -= sizes[j]
    assert total == 0
    return sizes


def cross(sizes):
    return sum(a * b for a, b in combinations(sizes, 2))


def balanced_checks():
    count = 0
    for total in range(1, 21):
        for small in product(range(1, 5), repeat=3):
            caps = (*small, total)
            optimum = max(cross((*z, total - sum(z)))
                          for z in product(*(range(c + 1) for c in small)) if sum(z) <= total)
            assert cross(balance(total, caps)) == optimum
            count += 1
    return count


def optimizer(n, m, h, rho):
    best = [None] * 4
    for (left, x), (right, y) in product(assignments(), repeat=2):
        choices = left + right
        for j in range(4):
            for capped in combinations(range(4), j):
                caps = [3**m + 2 * m + 1 + len(choices[i]) if i in capped else n
                        for i in range(4)]
                sizes = balance(n - 4, caps)
                value = x + y + turan(n - 4, 4) - cross(sizes)
                loss = max((value - rho + m - 2) // (m - 1),
                           h - 4 * 3**m - sum(map(len, choices)))
                if best[j] is None or (loss, value) < best[j][:2]:
                    best[j] = loss, value, sizes, choices, capped
    return best


def example(n, m, a=1, b=1):
    budget = exact_budget(n, a, b)
    h, rho = split(n, m, budget)
    best = optimizer(n, m, h, rho)
    loss = [row[0] for row in best]
    j = max(range(4), key=lambda i: i - loss[i])
    return h, rho, loss, j, best[j][1:]


def graph(m, sizes, choices, active, capped, deficit):
    """Check one construction with the specified contact sets."""
    n = sum(sizes) + 4
    g = Graph(n, 4)
    expected = set(range(4))
    deleted = set()
    parts = [range(4 + sum(sizes[:i]), 4 + sum(sizes[:i + 1])) for i in range(4)]
    for i, j in product((0, 1), (2, 3)):
        g.join(i, j)

    def user(v, pivots, letters, rows):
        assert v not in expected
        expected.add(v)
        for z in pivots:
            g.join(v, z)
        for letter, row in zip(letters, rows, strict=True):
            deleted.add(frozenset((v, row[letter])))

    for c, (a, b, x, y) in enumerate([(0, 1, 2, 3), (2, 3, 0, 1)]):
        rows = [[p[c * m + s] for p in parts] for s in range(m)]
        for s, row in enumerate(rows):
            expected.update(row)
            for z, v in product((a, b), row):
                g.join(z, v)
            deleted.add(frozenset((row[a], row[b])))
            for t, other in enumerate(rows):
                if t != s:
                    for label in (a, b, x):
                        deleted.add(frozenset((row[y], other[label])))
        for i, j in [(a, b), (b, a)]:
            words = list(product((j, x, y), repeat=m))
            words.sort(key=lambda w: 0 if j not in w else 1 + m - w.count(j))
            assert 2**m + 1 + 2 * m <= active[i] <= len(words)
            start = 2 * m + len(choices[i])
            for v, w in zip(parts[i][start:start + active[i]], words[:active[i]], strict=True):
                user(v, [i] if j in w else [a, b], w, rows)
        for i, j in [(x, y), (y, x)]:
            for s, mask in enumerate(choices[i]):
                user(parts[i][2 * m + s], [z for z in (a, b) if mask >> (z - a) & 1],
                     (j,) * m, rows)
        for s, u in enumerate(choices[x]):
            for t, v in enumerate(choices[y]):
                if u & v:
                    deleted.add(frozenset((parts[x][2 * m + s], parts[y][2 * m + t])))

    for p, other in combinations(parts, 2):
        for u, v in product(p, other):
            if frozenset((u, v)) not in deleted:
                g.join(u, v)
    for i, p in enumerate(parts):
        free = p[2 * m + len(choices[i]) + active[i]:]
        if i in capped:
            assert len(free) == 1
            expected.add(free[0])
        else:
            assert len(free) >= 2
    h = sum(active) + sum(map(len, choices))
    assert len(expected) == 4 + 8 * m + h + len(capped)
    assert g.deficit() == deficit
    assert g.finish(0, expected) == deficit
    return n * (n - 1) // 2 - turan(n, 4) + deficit


def formula_graph(n, a=1, b=1):
    m = 4
    h, rho, loss, j, (value, sizes, choices, capped) = example(n, m, a, b)
    assert h <= 4 * 3**m + 12
    active = [sizes[i] - 2 * m - len(choices[i]) - 1 if i in capped else 0
              for i in range(4)]
    remain = h - loss[j] - sum(map(len, choices)) - sum(active)
    for rank, i in enumerate(i for i in range(4) if i not in capped):
        active[i] = (remain + 3 - j - rank) // (4 - j)
    budget = exact_budget(n, a, b)
    deficit = budget - rho + value - (m - 1) * loss[j]
    assert deficit <= budget
    return graph(m, sizes, choices, active, capped, deficit)


def pattern_checks():
    options = list(assignments())
    assert len(options) == 16
    def minimum_cost(rows, w):
        return min(cost for choices, cost in rows if sum(map(len, choices)) >= w)
    assert [minimum_cost(options, w) for w in range(2, 7)] == [0, 1, 2, 4, 6]
    combined = [(left + right, x + y) for (left, x), (right, y) in product(options, repeat=2)]
    for w in range(13):
        assert minimum_cost(combined, w) == max(0, w - 4, 2 * w - 12)

    m = 2
    for (left, x), (right, y) in zip(options, reversed(options), strict=True):
        choices = left + right
        sizes = [18] * 4
        n = sum(sizes) + 4
        h = 4 * 3**m + sum(map(len, choices))
        deficit = (turan(n, 4) - turan(n - 4, 4) - 14 * m + 6 * m * (m - 1)
                   - 4 * 2**m - 6 + (m - 1) * h + x + y)
        graph(m, sizes, choices, [3**m] * 4, (), deficit)
    return len(options)


if __name__ == "__main__":
    print("Capped optima", balanced_checks(), "patterns", pattern_checks())
    cases = [368, 371, 372, 374, 375, 377, 383, 384, 390]
    print("Endpoint graphs", len(cases), "nonedges", sum(formula_graph(n) for n in cases))
    print("Interior graphs", 2, "nonedges", sum(formula_graph(n, 7, 8) for n in (483, 491)))
    assert example(372, 4)[:4] == (316, 0, [0, 1, 1, 1], 3)
    assert split(491, 4, exact_budget(491, 7, 8))[0] == 336
    assert split(492, 4, exact_budget(492, 7, 8))[0] == 337
