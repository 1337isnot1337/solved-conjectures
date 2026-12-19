"""Finite tests of the two high-rank constructions and the cycle formula."""

from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_examples.py")))
Graph, turan = tools["Graph"], tools["turan"]


def cycle_singles(n, r, m, budget):
    """Equation (2) of CYCLE.md. The caller is responsible for its hypotheses."""
    d = r - 1
    h = (budget - turan(n, r) + turan(n - 1, r) + d * m - d * comb(m, 2)) // (m - 1)
    return 1 + d * m + h


def cycle_graph(d, m, first, extra):
    r = d + 1
    h = 1 + d * m
    order = max(first, m + extra) + 3
    n = 1 + r * order
    graph = Graph(n, r)
    cells = [range(1 + s * d, 1 + (s + 1) * d) for s in range(m)]
    core = [range(h, h + order)]
    for _ in range(d):
        start = core[-1].stop
        core.append(range(start, start + order - m))
    assert core[-1].stop == n
    parts = [list(group) for group in core]
    missing = set()
    for s, cell in enumerate(cells):
        for a, v in enumerate(cell):
            parts[1 + a].append(v)
            for other in cells[s + 1 :]:
                missing.add(frozenset([v, other[(a + 1) % d]]))
    ordinary = sorted(
        product(range(d), repeat=m), key=lambda w: sum(bool(x) for x in w)
    )
    further = [w[::-1] for w in combinations_with_replacement(range(d - 1), m)]
    assert len(further) == comb(m + d - 2, d - 2)
    assert 1 + m * (d - 1) <= first <= len(ordinary)
    assert extra <= len(further)
    expected = set(range(h))
    for group, choices in [
        (core[0][:first], ordinary[:first]),
        (core[d][:extra], further[:extra]),
    ]:
        for x, w in zip(group, choices, strict=True):
            expected.add(x)
            for cell, a in zip(cells, w, strict=True):
                missing.add(frozenset([x, cell[a]]))
    for v in expected - {0}:
        graph.join(0, v)
    for group, other in combinations(parts, 2):
        for x, y in product(group, other):
            if frozenset([x, y]) not in missing:
                graph.join(x, y)
    cost = graph.deficit()
    assert cost == turan(n, r) - turan(n - 1, r) - d * m + d * comb(m, 2) + (m - 1) * (
        first + extra
    )
    for offset in [-1, 0, m - 2, m - 1]:
        assert cycle_singles(n, r, m, cost + offset) == len(expected) + offset // (
            m - 1
        )
    # The deleted pairs between cells are also blocked in these samples.
    assert graph.finish(h, expected) == cost


def base_words(choices):
    base = tuple(coord[0] for coord in choices)
    answer = [base]
    for i, coord in enumerate(choices):
        for value in coord[1:]:
            answer.append((*base[:i], value, *base[i + 1 :]))
    return answer


def window_graph(r, k, m, shared=0, smaller=0):
    assert 1 <= k <= r and m > shared
    assert (k == 1 and not shared) or (k > 1 and not smaller)
    cells = [[] for _ in range(k)]
    names = {}
    for i, group in enumerate(cells):
        for s in range(m):
            row = {}
            for j in range(r):
                if i == j:
                    continue
                if i == 1 and s < shared and j != 0:
                    row[j] = cells[0][s][j]
                else:
                    row[j] = v = k + len(names)
                    names[v] = j
            group.append(row)
    small = []
    for _ in range(smaller):
        row = {}
        for j in range(2, r):
            row[j] = v = k + len(names)
            names[v] = j
        small.append(row)
    h = k + len(names)
    words = [base_words([list(c.values()) for c in group]) for group in cells]
    secondary = [[v for j, v in row.items() if j != 1] for row in cells[0] + small]
    if k > 1:
        secondary.extend(list(row.values()) for row in cells[1][shared:])
    more = base_words(secondary)
    size = max(map(len, words)) + len(more) + 3
    n = h + size * r
    graph = Graph(n, r)
    expected = set(range(h))
    parts = [range(h + i, n, r) for i in range(r)]
    for a, b in combinations(parts, 2):
        for x, y in product(a, b):
            graph.join(x, y)
    for i, group in enumerate(cells):
        for cell in group:
            graph.complete([i, *cell.values()])
    for cell in small:
        graph.complete([0, *cell.values()])
    outside = sum((a & ((1 << h) - 1)).bit_count() for a in graph.adj[:h]) // 2
    for i, part in enumerate(parts):
        standard = words[i] if i < k else []
        for t, x in enumerate(part):
            seen = {v for v, label in names.items() if i != label}
            if t < len(standard):
                expected.add(x)
                seen -= set(standard[t])
                seen.add(i)
            elif i == 1 and t - len(standard) < len(more):
                expected.add(x)
                seen -= set(more[t - len(standard)])
                seen.update(range(min(k, 2)))
            for v in seen:
                graph.join(x, v)
    loss = k * (r - 1) * size + (m - 1) * sum(map(len, words))
    loss += len(more) * (len(secondary) - min(k, 2))
    edges = turan(n - h, r) + outside + h * (r - 1) * size - loss
    assert graph.deficit() == turan(n, r) - edges
    assert graph.finish(h, expected) <= turan(n, r) - edges


def order_test():
    tested = 0
    for d in range(3, 8):
        for m in range(2, 7):
            words = combinations_with_replacement(range(d - 1), m)
            selections = [
                s[::-1] for s in combinations_with_replacement(range(m), d - 1)
            ]
            for w in words:
                w = w[::-1]
                for s in selections:
                    assert any(w[i] == a for a, i in enumerate(s))
                    tested += 1
    print("Ordered word and coordinate comparisons", tested)


if __name__ == "__main__":
    order_test()
    cycles = windows = 0
    for d, m in [(3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)]:
        for x, y in [
            (1 + m * (d - 1), 0),
            (d**m, 0),
            (d**m, 1),
            (d**m, comb(m + d - 2, d - 2)),
        ]:
            cycle_graph(d, m, x, y)
            cycles += 1
    print("Cycle graphs", cycles)
    for r in range(4, 7):
        for m in [2, 3]:
            for smaller in [1, 2]:
                window_graph(r, 1, m, smaller=smaller)
                windows += 1
            for k, shared in product(range(2, r + 1), range(m)):
                window_graph(r, k, m, shared=shared)
                windows += 1
    print("Transition graphs", windows)
