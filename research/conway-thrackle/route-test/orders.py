"""Check whether the pair witnesses can use common orders on all retained sides."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from subprocess import run
from collections import Counter
from pathlib import Path
from check_short import bank_at, lift
from routes import Route, opposite, pair_cores
from export import emit, orbit, touching
from window import normal_faces
from routes import crossing
from itertools import permutations
from functools import lru_cache


def all_lifts(panel, parent, expected, start, end, extra):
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
            yield Route(start, tuple(path), end)
            return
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
            yield from search(g, z, index + (not new), cross and not new)
            path.pop()
            if x >= 0:
                passages[f].pop()
        return None

    if start is not None:
        f, p = panel.place[start]
        yield from search(f, p-1, 0, extra)
        return
    for f in range(len(panel.faces)):
        yield from search(f, -1, 0, extra)
    return None


@lru_cache(maxsize=None)
def orders(n):
    result = {}
    syms = list(permutations(range(n)))
    for i in range(n):
        for j in range(n):
            if i != j:
                result[i,j] = sum(1<<u for u,word in enumerate(syms)
                                  if word.index(i)<word.index(j))
    return result, (1<<len(syms))-1


def common_order(base,n,rs,stats):
    h=n+2
    before,full = orders(len(rs))
    choices=[]
    for i,j in combinations(range(len(rs)),2):
        adjacent = j==i+1
        panel,parent = base.draw(rs[i], n if i==0 else h, h+1,h)
        begin = bank_at(panel,h+1) if adjacent else None
        finish = bank_at(panel,n+1) if j==len(rs)-1 else None
        relation={}
        for r in all_lifts(panel,parent,rs[j].sides,begin,finish,not adjacent):
            signs=[]
            for d in r.sides:
                if d not in parent:continue
                x=crossing(d[2],h)
                if x not in d[:2]:continue
                side=parent[d]
                bank=min(side,opposite(side))
                forward=(d[0]==x)==(side==bank)
                signs.append((bank,before[i,j] if forward else before[j,i]))
            relation.setdefault(tuple(sorted(signs)),r)
        assert relation, (i, j)
        choices.append((i,j,relation))
        stats['relations']+=len(relation)
    choices.sort(key=lambda x:len(x[2]))
    def recur(k,allow,assigned):
        if k==len(choices):
            return assigned
        i,j,rel=choices[k]
        for signs,r in rel.items():
            current=allow.copy()
            for bank,mask in signs:
                tests=mask & current.get(bank,full)
                if not tests:break
                current[bank]=tests
            else:
                data=recur(k+1,current,assigned+[(i,j,r)])
                if data:return data
        return None
    return recur(0,{},[])


def trace_routes(base, i, n, executable):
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
    return routes


def main():
    stats = Counter()
    n=6
    covered=set()
    for i,g in enumerate(pair_cores(n,stats,True)):
        if not touching(g,n):continue
        key=normal_faces(g)
        if key in covered:continue
        rs=trace_routes(g,i,n,str(Path(__file__).resolve().with_name("short")))
        result=common_order(g,n,rs,stats)
        assert result, i
        stats["compatible"]+=1
        covered.update(orbit(g,n))
        if len(covered)%120==0:
            print(i,len(covered),dict(stats),flush=True)
    assert len(covered) == 728 and stats["compatible"] == 91
    print("final",dict(stats),len(covered))


if __name__=="__main__":
    main()
