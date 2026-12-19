"""Checks for ORDERED-TRIPODS.md. Run with Python 3, assertions enabled."""

from itertools import combinations, permutations


def chain(rows):
    if len(rows) == 2:
        (a, b), (c, d) = rows
        return a <= c and b <= d
    m = len(rows)
    return (all(rows[i][0] > rows[i+1][0] for i in range(m - 2))
            and rows[-2][0] <= rows[-1][0]
            and rows[0][1] <= rows[1][1]
            and all(rows[i][1] > rows[i+1][1] for i in range(1, m - 1))
            and all(rows[i][0] <= rows[i+2][1] for i in range(m - 2)))


def physically_connected(rows):
    # On the original cycle keep all ranks, even unused root tips.
    # At a duplicated rank use its tripod between the two outer tips.
    ranks = sorted({r for row in rows for r in row})
    tips = ranks + [r for a, b in rows for r in (b, a)]
    used = {r: [i for i in range(len(ranks), len(tips)) if tips[i] == r]
            for r in ranks}
    cuts = [(i, i + 1) for i in range(len(ranks), len(tips), 2)]
    selected = []
    for r, outer in used.items():
        if len(outer) == 1:
            outer.append(ranks.index(r))
            selected.append(ranks.index(r))
    cuts.extend(zip(selected[::2], selected[1::2]))

    def edge(x, y):
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)

    adj = {}
    for i in range(len(tips)):
        if not any(a <= i < b for a, b in cuts):
            # A subdivision separates adjacent blocks, including the wrap.
            edge(i, ("gap", i))
            edge(("gap", i), (i + 1) % len(tips))
    for r, (a, b) in used.items():
        edge(a, ("tripod", r))
        edge(("tripod", r), b)
    assert all(len(v) == 2 for v in adj.values())
    seen = set()
    todo = [next(iter(adj))]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(adj[v])
    return len(seen) == len(adj)


def weak_orders(length):
    # All ranks are used once or twice. Rows may coincide.
    for n in range(length, 2 * length + 1):
        counts = [0] * n

        def extend(rows):
            need = length - len(rows)
            if counts.count(0) > 2 * need:
                return
            if not need:
                yield tuple(rows)
                return
            allowed = [x for x in range(n) if counts[x] < 2]
            for a, b in combinations(allowed, 2):
                counts[a] += 1
                counts[b] += 1
                yield from extend(rows + [(a, b)])
                counts[a] -= 1
                counts[b] -= 1

        yield from extend([])


def double_cover(rows):
    return all(sum(a <= x < b for a, b in rows) >= 2
               for x in range(max(b for a, b in rows)))


def shortest(rows):
    for n in range(2, len(rows) + 1):
        for s in combinations(rows, n):
            if chain(s):
                return s
    return None


def check():
    tests = covers = paths = 0
    for n in range(2, 5):
        for rows in weak_orders(n):
            tests += 1
            full = double_cover(rows)
            if full:
                covers += 1
            if full or chain(rows):
                s = shortest(rows)
                assert s and physically_connected(s), (rows, s)
                paths += 1
    print("row lists, double covers, physical tests", tests, covers, paths)

    cycles = 0
    for n in range(3, 7):
        for tail in permutations(range(1, n)):
            ranks = (0,) + tail
            if ranks[1] > ranks[-1]:
                continue
            edges = [tuple(sorted((v, ranks[i-1]))) for i, v in enumerate(ranks)]
            assert double_cover(edges)
            for rows in permutations(edges):
                s = shortest(rows)
                assert s and physically_connected(s), (rows, s)
                cycles += 1
    print("ordered projection cycles", cycles)


if __name__ == "__main__":
    check()
