"""Check one-root transport decoding on Djematene's eight controls."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path
from sys import argv
from zipfile import ZipFile


def decode(mate, triangle, square):
    # Index each slot by (smaller parent, larger parent, direction).
    def slot(a, b, c):
        return (a, b, c) if a < b else (b, a, square[a, b][c])

    links, names = {}, {}
    for a, b in square:
        m = square[b, a][mate[b]]
        for c in mate:
            s = slot(a, b, c)
            links.setdefault(s, set())
            if c == mate[a]:
                v = b
            elif c == m:
                v = a
            elif c == b:
                v = tuple(sorted((a, m)))
            elif c == a:
                v = tuple(sorted((mate[a], triangle[a][b])))
            else:
                links[s].add(slot(a, c, b))
                continue
            assert names.setdefault(s, v) == v

    components = []
    unseen = set(links)
    while unseen:
        seed = unseen.pop()
        part, stack = {seed}, [seed]
        while stack:
            s = stack.pop()
            for t in links[s]:
                assert s in links[t]
                if t not in part:
                    part.add(t)
                    unseen.remove(t)
                    stack.append(t)
        labels = {names[s] for s in part if s in names}
        assert len(labels) <= 1
        if not labels:
            assert len(part) >= 3 and all(len(links[s]) == 2 for s in part)
            assert set(Counter(i for s in part for i in s[:2]).values()) == {2}
        components.append((part, next(iter(labels), None)))
    return components


def audit(n, x):
    def step(a, b, c):
        t, = n[a] & n[b]
        if c == b:
            return t
        if c == t:
            return a
        v, = (n[b] & n[c]) - {a}
        return v

    dirs = n[x]
    mate, tri, sq, truth = {}, {}, {}, {}
    lab = {v: tuple(sorted(n[v] & dirs)) for v in range(len(n)) if v != x and v not in dirs}
    lab.update({a: a for a in dirs})
    assert len(set(lab.values())) == len(n) - 1
    for a in dirs:
        b, = dirs & n[a]
        mate[a] = b
        tri[a] = {c: step(b, x, step(a, b, step(x, a, c))) for c in dirs}
    for a, b in permutations(dirs, 2):
        if mate[a] == b:
            continue
        r, = (n[a] & n[b]) - {x}
        image = {c: step(a, r, step(x, a, c)) for c in dirs}
        assert set(image.values()) == n[r]
        sq[a, b] = {c: step(b, x, step(r, b, v)) for c, v in image.items()}
        if a < b:
            truth.update({(a, b, c): lab[v] for c, v in image.items()})

    cycles, known = Counter(), 0
    for part, name in decode(mate, tri, sq):
        target, = {truth[s] for s in part}
        if name is not None:
            assert name == target
            known += len(part)
            continue
        cycles[len(part)] += 1
        avoid = set(target) | {mate[i] for i in target}
        assert all(not avoid.intersection(s[:2]) for s in part)
    assert known + sum(k * m for k, m in cycles.items()) == len(truth)
    return known, sorted(cycles.items())


if __name__ == "__main__":
    if not __debug__ or len(argv) != 2:
        raise SystemExit("Run with assertions enabled and the supplement zip as argument.")
    path = Path(argv[1])
    companion = run_path(str(Path(__file__).with_name("square-sign.py")))
    assert sha256(path.read_bytes()).hexdigest() == companion["DIGEST"]
    with ZipFile(path) as z:
        for name in companion["FILES"]:
            n = [set() for _ in range(243)]
            for line in z.read("supplement/graphs/" + name + ".edges").splitlines():
                a, b = map(int, line.split())
                assert a != b and a not in n[b]
                n[a].add(b)
                n[b].add(a)
            assert all(len(row) == 22 for row in n)
            assert all(len(n[i] & n[j]) == 2 - (i in n[j])
                       for i, j in combinations(range(243), 2))
            print(name, *audit(n, 0))
