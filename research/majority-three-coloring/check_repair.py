"""Reproduce the two finite examples in REPAIR.md, with no dependencies."""

from collections import deque
from itertools import combinations


def check_tournament(out, degree):
    n = len(out)
    assert n == 2 * degree + 1
    for v, row in enumerate(out):
        assert row <= set(range(n)) - {v} and len(row) == degree
    for u, v in combinations(range(n), 2):
        assert (v in out[u]) != (u in out[v])


def same(out, colors, v):
    return sum(colors[w] == colors[v] for w in out[v])


def violations(out, colors):
    return [v for v in range(len(out)) if 2 * same(out, colors, v) > len(out[v])]


def cycle_example():
    # Vertex labels follow research/wrap-codex2-2-1212/repair.md.
    out = [set() for _ in range(11)]
    for block in (range(3), range(3, 7), range(7, 11)):
        for i, v in enumerate(block):
            out[v].add(block[(i + 1) % len(block)])
        if len(block) == 4:
            out[block[0]].add(block[2])
            out[block[1]].add(block[3])
    for i in range(3):
        out[i].update(range(3, 7))
    for j in range(7, 11):
        out[j].update(range(3))
        for i in range(3, 7):
            if (i, j) in ((3, 9), (4, 10)):
                out[j].add(i)
            else:
                out[i].add(j)
    check_tournament(out, 5)
    for step, triangle in enumerate(("001", "101", "100", "110", "010", "011")):
        colors = list(map(int, triangle + "00112222"))
        assert len(violations(out, colors)) == 1
        counts = []
        for size in (2, 3):
            tried = valid = 0
            for group in combinations(range(11), size):
                if len({colors[v] for v in group}) != size:
                    continue
                for shift in range(1, size):
                    moved = colors.copy()
                    for j, v in enumerate(group):
                        moved[v] = colors[group[(j + shift) % size]]
                    tried += 1
                    valid += not violations(out, moved)
            counts.append((valid, tried))
        assert counts == ([(6, 40), (32, 96)] if step % 2 else [(10, 40), (13, 96)])
        print(triangle, "(valid, tested) for swaps and cycles", counts)


def balance(out, helpers, colors):
    # Move one win along a path of cross-class helper edges. These edges
    # affect neither the guard witnesses nor any inside count.
    while True:
        source = next((x for x in helpers if len(out[x]) > 109), None)
        if source is None:
            return
        pred = {source: None}
        queue = deque([source])
        while queue:
            v = queue.popleft()
            if len(out[v]) < 109:
                break
            for w in helpers:
                if colors[w] != colors[v] and w not in pred and w in out[v]:
                    pred[w] = v
                    queue.append(w)
        else:
            raise AssertionError("no balancing path")
        while v != source:
            u = pred[v]
            out[u].remove(v)
            out[v].add(u)
            v = u


def distance_four():
    colors = [v // 73 for v in range(219)]
    out = [set() for _ in colors]
    guards = [list(range(i, i + 18)) for i in (0, 73, 146)]
    helpers = [list(range(i + 18, i + 73)) for i in (0, 73, 146)]
    z = 5

    def edge(u, v):
        assert u != v and u not in out[v] and v not in out[u]
        out[u].add(v)

    for i in range(3):
        j = (i + 1) % 3
        for a, u in enumerate(guards[i]):
            # Circulant on 18 vertices, with the lower index winning diameters.
            for offset in range(1, 9 + (a < 9)):
                edge(u, guards[i][(a + offset) % 18])
            for b, v in enumerate(guards[j]):
                if (a - b) % 2 == 0:
                    edge(u, v)
                else:
                    edge(v, u)
        for a, u in enumerate(helpers[i]):
            for offset in range(1, 28):
                edge(u, helpers[i][(a + offset) % 55])
            for v in helpers[j]:
                edge(u, v)

    def fill(pool, chosen, target):
        assert len(chosen) <= target <= len(pool)
        rest = [v for v in pool if v not in chosen]
        return set(chosen + rest[:target - len(chosen)])

    for i in range(3):
        outside = helpers[(i + 1) % 3] + helpers[(i + 2) % 3]
        for a, u in enumerate(guards[i]):
            # Each home helper beats a consecutive triple of guards.
            losses = [v for b, v in enumerate(helpers[i]) if b % 6 == a // 3]
            losses = fill(helpers[i], losses, 1 + len(out[u].intersection(guards[i])) - (u == z))
            for v in helpers[i]:
                if v in losses:
                    edge(v, u)
                else:
                    edge(u, v)
            # Each outside helper loses to a residue class of guards.
            wins = [v for b, v in enumerate(outside) if b % 3 == a % 3]
            wins = fill(outside, wins, 37 - (u == z))
            for v in outside:
                if v in wins:
                    edge(u, v)
                else:
                    edge(v, u)

    balance(out, helpers[0] + helpers[1] + helpers[2], colors)
    check_tournament(out, 109)
    assert violations(out, colors) == [z]
    for i in range(3):
        for g in guards[i]:
            assert same(out, colors, g) == 54 + (g == z)
        # For every entrant x and possible departure y, find y -> g -> x.
        for x in range(219):
            if colors[x] == i:
                continue
            for y in guards[i] + helpers[i]:
                assert any(g in out[y] and x in out[g] for g in guards[i])

    repaired = colors.copy()
    for v in (0, 9, 91, 95):
        repaired[v] = 1 - colors[v]
    assert sum(a != b for a, b in zip(colors, repaired)) == 4
    assert not violations(out, repaired)
    print("219 vertices, one violation, every guard witness checked, four changes suffice")
    return out, colors


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cycle_example()
    distance_four()
