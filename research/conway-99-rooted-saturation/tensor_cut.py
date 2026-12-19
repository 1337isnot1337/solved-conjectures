"""Expand the rooted matching inequality into ordinary subgraph counts.

Requires pynauty==2.8.8.1. All arithmetic in the expansion is integral.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

import pynauty


# Index in Davis's ordinary-core list, coefficient, archived value, adjacency row masks.
TABLE = [
    (0, 2101561, 1, ()),
    (1, -1485, 0, (28, 56, 49, 35, 7, 14)),
    (2, -1350, 243, (56, 104, 112, 67, 69, 7, 30)),
    (4, -243, 378, (88, 112, 224, 193, 131, 134, 15, 60)),
    (5, -243, 825, (152, 112, 224, 193, 67, 134, 30, 45)),
    (7, 378, 8147, (56, 208, 224, 97, 131, 13, 14, 22)),
    (8, 54, 645, (56, 208, 224, 97, 131, 141, 14, 54)),
    (17, 81, 25750, (112, 208, 416, 448, 131, 261, 11, 30, 44)),
    (21, 162, 4253, (112, 208, 352, 448, 131, 261, 15, 26, 44)),
    (27, 81, 9455, (176, 304, 224, 448, 259, 7, 268, 13, 90)),
    (33, 81, 13849, (104, 208, 416, 321, 386, 261, 11, 22, 60)),
    (249, -27, 80364, (176, 608, 448, 832, 385, 515, 14, 21, 28, 42)),
    (307, -27, 278553, (208, 352, 608, 896, 385, 518, 7, 25, 26, 44)),
]


def graph(rows):
    return pynauty.Graph(len(rows), adjacency_dict={
        i: [j for j in range(len(rows)) if mask >> j & 1] for i, mask in enumerate(rows)
    })


def key(rows):
    return pynauty.certificate(graph(rows)) if rows else b""


def allowed(g):
    return all((u & g[j]).bit_count() <= 2 - (u >> j & 1)
               for i, u in enumerate(g) for j in range(i))


def link(g, i, j):
    g[i] |= 1 << j
    g[j] |= 1 << i


memo = {b"": {b"": 1}}


def injective(g):
    """Linear form for the number of injective edge-preserving maps."""
    if not allowed(g):
        return {}
    code = key(g)
    if code in memo:
        return memo[code]
    n = len(g)
    i = min(range(n), key=lambda j: g[j].bit_count())
    d = g[i].bit_count()
    if d >= 3:
        _, a, e, _, _ = pynauty.autgrp(graph(g))
        assert e == 0 and a == int(a)
        memo[code] = {code: int(a)}
        return memo[code]
    keep = [j for j in range(n) if j != i]
    neighbors = [j for j, u in enumerate(keep) if g[i] >> u & 1]
    h = [sum(((g[x] >> y) & 1) << j for j, y in enumerate(keep)) for x in keep]
    factor = [99 - len(h), 14, 2][d]
    ans = Counter({b: z * factor for b, z in injective(h).items()})
    if d == 2:
        t = h.copy()
        link(t, *neighbors)
        ans.subtract(injective(t))
    if d:
        for j in range(n - 1):
            if j not in neighbors:
                t = h.copy()
                for k in neighbors:
                    link(t, j, k)
                ans.subtract(injective(t))
    memo[code] = {b: z for b, z in ans.items() if z}
    return memo[code]


def quotients(g, labels=(), rows=()):
    """Enumerate independent-set partitions, ordering blocks by first occurrence."""
    i = len(labels)
    if i == len(g):
        yield rows
        return
    targets = {labels[j] for j in range(i) if g[i] >> j & 1}
    for v in range(len(rows) + 1):
        if v in targets:
            continue
        h = list(rows)
        if v == len(rows):
            h.append(0)
        for j in targets:
            link(h, v, j)
        if allowed(h):
            yield from quotients(g, labels + (v,), h)


def pieces():
    # The three terminals are flagged in cyclic order. The last two vertices
    # of a house are the ends of the edge in the neighborhood of the root.
    yield -33, (0, 0, 0), (0,)
    yield -8, (0, 1, 2), (6, 5, 3)
    house = [0] * 5
    for i, j in [(0, 1), (0, 3), (1, 4), (2, 3), (2, 4), (3, 4)]:
        link(house, i, j)
    for i in range(3):
        yield 1, (i, (i + 1) % 3, (i + 2) % 3), tuple(house)


def expand():
    # Contract each pair of flags against three factors 27 I - 9 A + J.
    graphs = {}
    weights = Counter()
    for (a, x, g), (b, y, h) in product(pieces(), repeat=2):
        for ops in product((27, -9, 1), repeat=3):
            k = a * b
            labels = list(range(len(g) + len(h)))
            pairs = list(zip(x, (j + len(g) for j in y), ops))
            for u, v, op in pairs:
                k *= op
                if op == 27:
                    labels = [labels[u] if t == labels[v] else t for t in labels]
            index = {v: j for j, v in enumerate(sorted(set(labels)))}
            image = [index[v] for v in labels]
            rows = [0] * len(index)
            for i, mask in enumerate(g + tuple(z << len(g) for z in h)):
                for j in range(i):
                    if mask >> j & 1:
                        link(rows, image[i], image[j])
            for u, v, op in pairs:
                if op == -9:
                    link(rows, image[u], image[v])
            if any(mask >> j & 1 for j, mask in enumerate(rows)):
                continue
            c = key(rows)
            weights[c] += k
            graphs[c] = rows
    result = Counter()
    for c, k in weights.items():
        for h in quotients(graphs[c]):
            for t, z in injective(h).items():
                result[t] += k * z
    return {t: z for t, z in result.items() if z}


if __name__ == "__main__":
    if sys.flags.optimize:
        raise SystemExit("Run without Python optimization to retain the checks.")
    assert expand() == {key(g): 324 * c for i, c, v, g in TABLE}
    print("Exact expansion verified on", len(TABLE), "terms")
    if len(sys.argv) > 1:
        data = Path(sys.argv[1]).read_bytes()
        assert sha256(data).hexdigest() == "0b78eb2cfc0966f66d72b083f71315e4a079e4b25f59f276c58dd93d189b49df"
        values = json.loads(data)["rounded_core_values"]
        assert all(values[i] == v for i, c, v, g in TABLE)
        print("Archived coordinates verified")
    old = sum(c * v for _, c, v, _ in TABLE)
    # The c9911 repair changes two of the coordinates used here.
    new = sum(c * {249: 80332, 307: 278471}.get(i, v) for i, c, v, _ in TABLE)
    assert (old, new) == (-432821, -429743)
    print("Davis", old, "c9911", new)
