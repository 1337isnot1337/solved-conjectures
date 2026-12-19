"""Small-state checks of the one-hole orbit argument. Run with Python 3.12."""

from collections import Counter, deque
from itertools import combinations, product


def inspect(k, n, types):
    """Test an uncolorable system with k blocking types locally at every hole."""
    edges = [(t, frozenset(e)) for t, group in enumerate(types) for e in group]
    assert all(len(a) >= 2 for _, a in edges)
    for (t, a), (u, b) in combinations(edges, 2):
        if t == u:
            assert len(a & b) != 1
    colors = range(k)
    vertices = range(n)

    def proper(s):
        return all(-1 in (c := {s[v] for v in e}) or len(c) > 1 for _, e in edges)

    assert not any(proper(s) for s in product(colors, repeat=n))
    for d in range(1, k):
        # Any improvement has a subcoloring of size exactly one above the bound.
        goal = d * ((n - 1) // k) + 1
        for domain in combinations(vertices, goal):
            for colors_on_domain in product(range(d), repeat=goal):
                trial = [-1] * n
                for u, color in zip(domain, colors_on_domain):
                    trial[u] = color
                assert not proper(trial)
    states = set()
    for x in vertices:
        for s in product(colors, repeat=n - 1):
            p = s[:x] + (-1,) + s[x:]
            if proper(p):
                states.add(p)
    assert {s.index(-1) for s in states} == set(vertices)
    labels = {}
    adjacency = {}
    for s in states:
        x = s.index(-1)
        assert len({s.count(i) for i in colors}) == 1
        labels[s] = {}
        adjacency[s] = {}
        for i in colors:
            block = [(t, e) for t, e in edges if x in e and all(s[v] == i for v in e - {x})]
            least = [(t, e) for t, e in block if not any(f < e for _, f in block)]
            (t, e), = least
            labels[s][i] = t
            for y in e - {x}:
                p = list(s)
                p[y], p[x] = -1, i
                assert tuple(p) in states
                adjacency[s][tuple(p)] = i
        assert len(set(labels[s].values())) == k

    def local_components(support, t):
        parts = []
        for u, e in edges:
            if t != u or not e <= support:
                continue
            merged = set(e)
            for part in parts[:]:
                if part & e:
                    merged.update(part)
                    parts.remove(part)
            parts.append(merged)
        return parts

    def orbit(s, subset):
        reached = {s}
        queue = deque([s])
        while queue:
            for p, i in adjacency[queue.popleft()].items():
                if i in subset and p not in reached:
                    reached.add(p)
                    queue.append(p)
        return reached

    assert orbit(next(iter(states)), colors) == states
    count = 0
    for pair in combinations(colors, 2):
        left = states.copy()
        while left:
            start = next(iter(left))
            component = orbit(start, pair)
            left -= component
            count += 1
            support = {s.index(-1) for s in component}
            active = {}
            for s in component:
                x = s.index(-1)
                a = {labels[s][i] for i in pair}
                assert active.setdefault(x, a) == a
            parts = [(t, part) for t in range(len(types))
                     for part in local_components(support, t)]
            assert {(t, v) for t, part in parts for v in part} == {
                (t, v) for v in support for t in active[v]
            }
            for s in component:
                a, b = pair
                flipped = tuple(a + b - c if v in support and c != -1 else c
                                for v, c in enumerate(s))
                assert flipped in component
                for t, part in parts:
                    repaired = Counter(s[v] if s[v] != -1 else
                                       a + b - next(i for i in pair if labels[s][i] == t)
                                       for v in part)
                    assert repaired[a] == repaired[b]
    return len(states), count


def selection_check():
    """Run the two-part selection argument on relabeled matroids."""
    from random import Random

    rng = Random(842)
    lines = "abc ade afg bdf beg cdg cef".split()
    fano = [set(range(7)) - {ord(c) - 97 for c in line} for line in lines]
    # The seven complements have circuit elimination and meet in two points.
    for a, b in combinations(fano, 2):
        assert len(a & b) == 2
        for x in a & b:
            assert any(e <= (a | b) - {x} for e in fano)

    runs = 0
    for k in (2, 4, 6, 8, 10):
        for m in (3, 4, 6):
            n = k * m + 1
            for _ in range(10):
                systems = []
                parts = []
                for t in range(k):
                    perm = list(range(n))
                    rng.shuffle(perm)
                    group = []
                    for p in range(0, n, 7):
                        group.extend({perm[p + v] for v in e} for e in fano if p + max(e) < n)
                    systems.append(group)
                    a, b = set(), set()
                    for v in perm:
                        if any(e <= a | {v} for e in group):
                            b.add(v)
                        else:
                            a.add(v)
                    assert not any(e <= a or e <= b for e in group)
                    parts.append((a, b))

                pool = set(range(n))
                chosen = set()
                while pool:
                    a, b = sorted(parts[0], key=len, reverse=True)
                    assert len(a) > len(b)
                    v = next(x for x in sorted(a)
                             if not any(e <= chosen | b | {x} for e in systems[0]))
                    used = {v}
                    for group, (a, b) in zip(systems[1:], parts[1:]):
                        opposite = b if v in a else a
                        bad = [e for e in group if e <= chosen | opposite | {v}]
                        if bad:
                            assert len(bad) == 1
                            used.add(min(bad[0] & opposite))
                    chosen.add(v)
                    assert len(used) <= k
                    used.update(sorted(pool - used)[:k - len(used)])
                    pool -= used
                    for group, (a, b) in zip(systems, parts):
                        a -= used
                        b -= used
                        assert a | b == pool
                        assert not any(e <= chosen | a or e <= chosen | b for e in group)
                assert len(chosen) == m + 1
                runs += 1
    print("selection runs", runs)


def main():
    selection_check()
    for k in range(2, 6):
        graph = [[e] for e in combinations(range(k + 1), 2)]
        print(f"K{k + 1}", inspect(k, k + 1, graph))
    for n in (5, 7, 9):
        cycle = [[(i, (i + 1) % n)] for i in range(n)]
        print(f"C{n}", inspect(2, n, cycle))
    for r in range(2, 5):
        common = tuple(range(2, 2 * r + 1))
        groups = [[(0, 1)]] + [list(combinations((v,) + common, r + 1)) for v in (0, 1)]
        print(f"capacity {r}", inspect(2, 2 * r + 1, groups))
    leaves = [(3 * i + 1, 3 * i + 2) for i in range(3)]
    groups = [[a + b for a, b in combinations(leaves, 2)]]
    groups += [[(3 * i, leaves[i][j]) for i in range(3)] for j in (0, 1)]
    print("three bundles", inspect(2, 9, groups))


if __name__ == "__main__":
    main()
