"""Verify four-route witnesses with the Python drawing routines.

The C++ search provides only a list of base darts for each of four
edges. Reconstruct a separate plane drawing for each pair in Python.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from pathlib import Path
from subprocess import run
from routes import Route, opposite, pair_cores
from export import emit, orbit, touching
from window import normal_faces


def bank_at(panel, v):
    (d,) = [d for d in panel.place if d[0] == v]
    return d


def lift(panel, parent, expected, start, end, extra):
    """Match the projection while enumerating the inserted crossings.
    Use an additional crossing of the newest edge exactly when requested.
    """
    passages = [[] for _ in panel.faces]
    path = []

    def good(f, x, y):
        if x < 0:
            return True
        a, b = sorted((x, y))
        for u, v in passages[f]:
            if (a < u < b) != (a < v < b):
                return False
        return True

    def search(f, x, index, cross):
        if index == len(expected) and not cross:
            if end is not None:
                g, pos = panel.place[end]
                if f != g or not good(f, x, pos-1):
                    return None
            return Route(start, tuple(path), end)
        for d in panel.faces[f]:
            new = d not in parent
            if new:
                if not cross:
                    continue
            elif index == len(expected) or parent[d] != expected[index]:
                continue
            y = panel.place[d][1]
            if not good(f, x, y):
                continue
            if x >= 0:
                passages[f].append((x, y))
            path.append(d)
            g, z = panel.place[opposite(d)]
            answer = search(g, z, index + (not new), cross and not new)
            if answer is not None:
                return answer
            path.pop()
            if x >= 0:
                passages[f].pop()
        return None

    if start is not None:
        f, p = panel.place[start]
        return search(f, p-1, 0, extra)
    for f in range(len(panel.faces)):
        answer = search(f, -1, 0, extra)
        if answer is not None:
            return answer
    return None


def check(base, i, n, executable):
    h = n+2
    with redirect_stdout(StringIO()) as out:
        emit(base, i, h, n, n+1)
    z = run([executable, "trace"], input=out.getvalue(), text=True,
            capture_output=True, check=True)
    index, length, *_ = map(int, z.stdout.split())
    assert index == i and length == 6
    record = z.stderr.splitlines()[0].split(" |")
    assert len(record) == 5 and record[0] == "surviving list "+str(i)
    names = []
    for d in base.place:
        if d not in names:
            names.extend((d, opposite(d)))
    sides = [tuple(names[int(j)] for j in item.split()) for item in record[1:]]
    core = set(range(h))
    routes = []
    for t, word in enumerate(sides):
        missing = {n} if t == 0 else {n+1} if t == 3 else set()
        assert sorted(d[2] for d in word) == sorted(core - missing)
        first = bank_at(base,n) if t == 0 else None
        last = bank_at(base,n+1) if t == 3 else None
        r = Route(first,word,last)
        assert lift(base,{d:d for d in base.place},word,first,last,False) == r
        routes.append(r)
    for a,b in combinations(range(4),2):
        old, new = routes[a], routes[b]
        panel, parent = base.draw(old, n if a == 0 else h, h+1,h)
        panel.audit()
        adjacent = b == a+1
        start = bank_at(panel,h+1) if adjacent else None
        end = bank_at(panel,n+1) if b==3 else None
        r = lift(panel,parent,new.sides,start,end,not adjacent)
        assert r is not None, (i,a,b)
        assert tuple(parent[d] for d in r.sides if d in parent) == new.sides
        assert sum(d[2]==h for d in r.sides) == int(not adjacent)
        x, y = h+1 if adjacent else h+2, n+1 if b==3 else h+3
        result,_ = panel.draw(r,x,y,h+1)
        result.audit()


def main():
    p = ArgumentParser()
    p.add_argument("--solver",default=str(Path(__file__).resolve().with_name("short")))
    args = p.parse_args()
    stats = Counter()
    n = 6
    seen, covered = set(), set()
    for i,g in enumerate(pair_cores(n,stats,True)):
        if not touching(g,n):
            stats["alternating"] += 1
            continue
        key = normal_faces(g)
        assert key not in seen
        seen.add(key)
        if key in covered:
            continue
        check(g,i,n,args.solver)
        stats["four-route witnesses"] += 1
        relatives = set(orbit(g,n))
        assert key in relatives and not relatives & covered
        covered.update(relatives)
    assert seen == covered
    print(dict(stats),"checked",len(seen))


if __name__ == "__main__":
    main()
