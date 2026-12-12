"""Check magnitude normalization by enumerating circuits and terminal subregions."""

from collections import Counter
from fractions import Fraction

from verify_matching_switch_wires import repeated, stars
from verify_private_bisection_entropy import flows


def circuits(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i, 1))
        adjacency[v].append((u, i, -1))
    result = []
    for root in range(n):
        stack = [(root, {root}, [])]
        while stack:
            u, sites, arcs = stack.pop()
            for v, i, direction in adjacency[u]:
                if v == root and len(sites) >= 3:
                    result.append((sites, arcs + [(i, direction)]))
                elif v > root and v not in sites:
                    stack.append((v, sites | {v}, arcs + [(i, direction)]))
    return result


def types(n, edges, f):
    rows = stars(n, edges, f)
    assert all(sum(row) % 5 == 0 for row in rows) and all(f)
    return [min(x, 5 - x) for x in map(repeated, rows)]


def check(n, edges):
    cycles = circuits(n, edges)
    count = Counter()
    preferences = [[1] * n, [2] * n, [1 + (v % 3 == 0) for v in range(n)]]
    for initial in flows(n, edges):
        for preference in preferences:
            for protected in [set(), {0}, {1, len(edges) - 1}]:
                f = initial.copy()
                while True:
                    mag = types(n, edges, f)
                    for sites, arcs in cycles:
                        if any(i in protected for i, _ in arcs):
                            continue
                        c = mag[next(iter(sites))]
                        if any(mag[v] != c or preference[v] == c for v in sites):
                            continue
                        scale = 1 if c == 2 else 2
                        values = {scale * f[i] * direction % 5 for i, direction in arcs}
                        if values == {2, 3}:
                            shift = 1
                        elif values == {2, 4}:
                            shift = 2
                        elif values == {2, 3, 4}:
                            shift = -1
                        else:
                            continue
                        old = f.copy()
                        for i, direction in arcs:
                            f[i] = (f[i] + direction * shift * pow(scale, -1, 5)) % 5
                        changed = types(n, edges, f)
                        assert all(mag[v] == changed[v] or changed[v] == preference[v]
                                   for v in range(n))
                        assert mag != changed
                        assert all(old[i] == f[i] for i in protected)
                        count[f"shift {shift}"] += 1
                        break
                    else:
                        break
                for c in (1, 2):
                    eligible = [v for v in range(n) if mag[v] == c != preference[v]]
                    for mask in range(1, 1 << len(eligible)):
                        sites = {v for j, v in enumerate(eligible) if mask & (1 << j)}
                        inner = sum(i not in protected and u in sites and v in sites
                                    for i, (u, v) in enumerate(edges))
                        boundary = 3 * len(sites) - 2 * inner
                        assert 4 * len(sites) <= (boundary - 1) ** 2
                        girth = min((len(s) for s, _ in cycles if s <= sites), default=0)
                        assert girth <= boundary
                        count["regions"] += 1
                count["normalized rows"] += 1
    return count


if __name__ == "__main__":
    graphs = [
        (6, [(i, j) for i in range(3) for j in range(3, 6)]),
        (8, [(v, v ^ x) for v in range(8) for x in (1, 2, 4) if v < v ^ x]),
        (10, [(i, (i + 1) % 5) for i in range(5)]
         + [(i, i + 5) for i in range(5)]
         + [(i + 5, 5 + (i + 2) % 5) for i in range(5)]),
    ]
    counts = Counter()
    for n, edges in graphs:
        counts.update(check(n, edges))
    assert all(counts[f"shift {s}"] for s in (-1, 1, 2))
    assert all(6 * (Fraction(4, 3) ** h - 1) > (h - 1) ** 2 for h in range(2, 7))
    for base, multiplier, target in [(Fraction(4, 3), 6, 4), (Fraction(3, 2), 4, 6),
                                     (Fraction(5, 3), 3, 10)]:
        assert multiplier * (base ** 6 - 1) > 6 * target
        assert multiplier * (base - 1) * base ** 6 > target
    base = Fraction(9, 5)
    assert Fraction(5, 2) * (base ** 7 - 1) > 3 + 11 ** 2
    assert 2 * base ** 7 > 23 and 2 * (base - 1) * base ** 7 > 2
    assert 1 + Fraction(7, 2) * (base ** 6 - 1) > 103
    assert Fraction(5, 2) * (base ** 6 - 1) > 82
    assert 2 - Fraction(11, 82) > Fraction(13, 7)
    assert 2 * sum(Fraction(13, 7) ** j for j in range(6)) > 3 + Fraction(19 ** 2, 4)
    for s in (17, 24):
        assert (s - 12) * (3 * s - 12) - 90 * (s - 12) < 0
    for s in (25, 103):
        assert (s - 126) * (3 * s - 12) + 6192 < 0
    initial = Fraction(22, 17)
    assert 2 * sum(initial ** j for j in range(7)) > 30
    assert 2 * initial ** 7 > 4
    for ratio, multiplier, slope, target in [
        (Fraction(3, 2), 4, 6, 39),
        (Fraction(5, 3), 3, 10, 65),
    ]:
        assert multiplier * (ratio ** 7 - 1) > 7 * slope + Fraction(slope, 2)
        assert multiplier * (ratio - 1) * ratio ** 7 > slope
        assert 1 + (ratio + 1) * sum(ratio ** j for j in range(6)) > target
    assert 1 + (initial + 1) * sum(initial ** j for j in range(6)) > 26
    assert 1 + Fraction(7, 2) * (base ** 6 - 1) > 3 + Fraction(21 ** 2, 4)
    assert Fraction(5, 2) * (base ** 7 - 1) > 3 + Fraction(23 ** 2, 4)
    assert 2 * base ** 7 > 24 and 2 * (base - 1) * base ** 7 > 2
    print(dict(sorted(counts.items())))
