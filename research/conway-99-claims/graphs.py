"""Audit plain adjacency rows, JSON triangle lists or a JSON object with blocks.

The printed error counts use all ordered entries and the three disjoint classes
diagonal, edges and nonedges. Run with no arguments for two packing controls.
"""

import json
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys


def read_graph(path):
    data = path.read_bytes()
    print(path.name, sha256(data).hexdigest())
    if path.suffix != ".json":
        return [list(map(int, line.strip())) for line in data.decode().splitlines()]
    triples = json.loads(data)
    if isinstance(triples, dict):
        triples = triples["blocks"]
    a = [[0] * 99 for _ in range(99)]
    for block in triples:
        assert len(block) == len(set(block)) == 3 and all(0 <= x < 99 for x in block)
        for x, y in combinations(block, 2):
            assert not a[x][y]
            a[x][y] = a[y][x] = 1
    return a


def inspect(a):
    assert len(a) == 99 and all(len(row) == 99 for row in a)
    assert all(a[i][j] in (0, 1) and a[i][j] == a[j][i]
               and (i != j or not a[i][j]) for i in range(99) for j in range(99))
    degrees = Counter(map(sum, a))
    failures = Counter()
    excess = ordered = triangles = 0
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            common = sum(v * w for v, w in zip(x, y))
            error = common + a[i][j] - 2 - 12 * (i == j)
            ordered += error != 0
            if i < j:
                triangles += common * a[i][j]
                excess += error > 0
                failures[a[i][j]] += error != 0
    assert ordered == 99 - degrees[14] + 2 * sum(failures.values())
    print("degree counts", sorted(degrees.items()), "triangles", triangles // 3,
          "ordered errors", ordered, "bad edges", failures[1],
          "bad nonedges", failures[0], "over capacity", excess,
          "Conway", ordered == 0 and degrees[14] == 99)
    return triangles // 3, excess


def hamming_blocks(dimensions, connect):
    a = [[0] * 99 for _ in range(99)]
    start = 0
    for dimension in dimensions:
        words = list(product(range(3), repeat=dimension))
        if start and connect:
            a[start - 1][start] = a[start][start - 1] = 1
        for i, x in enumerate(words, start):
            for j, y in enumerate(words, start):
                a[i][j] = int(sum(u != v for u, v in zip(x, y)) == 1)
        start += len(words)
    assert start == 99
    return a


if __name__ == "__main__":
    assert inspect(hamming_blocks([2] * 11, False)) == (66, 0)
    assert inspect(hamming_blocks([4, 2, 2], True)) == (120, 0)
    for filename in sys.argv[1:]:
        inspect(read_graph(Path(filename)))
