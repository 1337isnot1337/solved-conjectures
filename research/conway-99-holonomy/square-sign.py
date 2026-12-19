"""Replay the local square-parity audit on Djematene's versioned supplement."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from sys import argv
from zipfile import ZipFile


FILES = (
    "bvls243", "twin243", "gamma3_aut864", "gamma4_aut3888",
    "new243_tricayley_Z3x4_grids25", "new243_trade_aut108",
    "new243_trade_aut162", "new243_trade_aut108_b",
)
DIGEST = "4e22ba9c83d8f7741ec77e1d3899659e71c85f90a8a41ceb6e34df841b766105"
# Two cyclic returns based at 0, an odd power, and its transposed labels.
WITNESSES = {
    6: ((1, 82, 127), (3, 165, 127), 33, {2, 40}),
    7: ((40, 144, 95), (53, 167, 196), 91, {43, 71}),
    8: ((33, 220, 209), (27, 108, 209), 15, {57, 63}),
}


def cycles(p):
    p = p.copy()
    result = []
    while p:
        x = min(p)
        part = [x]
        y = p.pop(x)
        while y != x:
            part.append(y)
            y = p.pop(y)
        result.append(part)
    return result


def audit(i, data):
    n = [set() for _ in range(243)]
    for line in data.splitlines():
        x, y = map(int, line.split())
        assert 0 <= x < 243 and 0 <= y < 243 and x != y and y not in n[x]
        n[x].add(y)
        n[y].add(x)
    assert all(len(row) == 22 for row in n)
    assert all(len(n[x] & n[y]) == 2 - (y in n[x])
               for x, y in combinations(range(243), 2))
    closed = [row | {x} for x, row in enumerate(n)]
    steps, layers = {}, {}
    for x, row in enumerate(n):
        for y in row:
            step = {}
            for u in closed[x]:
                if u in closed[y]:
                    step[u] = u
                else:
                    step[u], = (n[u] & n[y]) - {x}
            assert set(step.values()) == closed[y]
            steps[x, y] = step
            if x > y:
                continue
            free = closed[x] ^ closed[y]
            assert all(len(n[v] & free) == 2 for v in free)
            lengths = []
            while free:
                queue = [free.pop()]
                for v in queue:
                    for w in n[v] & free:
                        free.remove(w)
                        queue.append(w)
                assert len(queue) % 4 == 0
                lengths.append(len(queue))
            layers[x, y] = layers[y, x] = sorted(lengths)

    def loop(path, cyclic=False):
        values = n[path[0]] if cyclic else closed[path[0]]
        p = {v: v for v in values}
        for x, y in zip(path, path[1:]):
            step = steps[x, y]
            if cyclic:
                z, = n[x] & n[y]
                step = dict(step)
                step.update({x: y, y: z, z: x})
            p = {v: step[w] for v, w in p.items()}
        assert set(p.values()) == values
        return p

    bad = odd = total = 0
    for x, row in enumerate(n):
        for y, w in combinations(sorted(row), 2):
            if x > y or w in n[y]:
                continue
            z, = (n[y] & n[w]) - {x}
            if z < x:
                continue
            path = (x, y, z, w, x)
            parts = cycles(loop(path))
            signs = (23 - len(parts)) % 2
            sizes = [layers[a, b] for a, b in zip(path, path[1:])]
            if i == 3 and path == (0, 5, 148, 18, 0):
                print("Example", path, parts, sizes)
                assert sorted(map(len, parts)) == [1, 1, 3, 5, 13]
                assert list(map(len, sizes)) == [7, 6, 5, 5]
            total += 1
            odd += signs
            bad += (signs + sum(map(len, sizes))) % 2
    assert total == 13365 and odd % 2 == 0
    print(i, "squares", total, "odd", odd, "violations", bad)

    if i in WITNESSES:
        a, b, power, pair = WITNESSES[i]
        for middle in (a, b):
            assert len({0, *middle}) == 4
            assert all(y in n[x] for x, y in zip((0, *middle), (*middle, 0)))
        g, h = (loop((0, *mid, 0), cyclic=True) for mid in (a, b))
        p = {x: x for x in n[0]}
        for _ in range(power):
            p = {x: g[y] for x, y in p.items()}
        assert {x for x in p if p[x] != x} == pair
        # Conjugation by h gives every edge of a connected graph.
        edges = set()
        for _ in range(22 * 22):
            edges.add(frozenset(pair))
            pair = {h[x] for x in pair}
        seen = {min(n[0])}
        for _ in range(21):
            seen.update(*(e for e in edges if seen & e))
        assert seen == n[0]
        print("Cycle sizes", sorted(map(len, cycles(h))), "conjugates", len(edges))


if __name__ == "__main__":
    if not __debug__ or len(argv) != 2:
        raise SystemExit("Run with assertions enabled and the supplement zip as argument.")
    archive = Path(argv[1])
    assert sha256(archive.read_bytes()).hexdigest() == DIGEST
    with ZipFile(archive) as z:
        for index, name in enumerate(FILES, 1):
            audit(index, z.read("supplement/graphs/" + name + ".edges"))
