"""Verify every exact compressed four-start routing certificate."""
import itertools
import json
from pathlib import Path

def baseline(x, order):
    p = [x]
    for j in order:
        p.append(p[-1] ^ (1 << j))
    return p

def check(n, routes, target):
    mask = (1 << n) - 1
    if set(routes) != set(range(1 << n)):
        raise ValueError("not every source has a path")
    if {p[-1] for p in routes.values()} != set(routes):
        raise ValueError("the listed endpoints are not a permutation")
    used = set()
    for x, p in routes.items():
        if p[0] != x or p[-1] != target.get(x, x ^ mask):
            raise ValueError(f"wrong endpoint for {x}")
        if len(set(p)) != len(p) or not all(0 <= v <= mask for v in p):
            raise ValueError(f"not a simple in-range path for {x}")
        for u, v in zip(p, p[1:]):
            if (u ^ v).bit_count() != 1 or (u, v) in used:
                raise ValueError(f"nonarc or repeated directed arc: {(u,v)}")
            used.add((u, v))
    return len(used)

def expand_once(n, full, target, order):
    blocks = [[0, 1]] + [[j+1] for j in range(1, n)]
    expanded_order = [j for i in order for j in blocks[i]]
    def repeat(x):
        return sum(1 << j for i in range(n) if x >> i & 1 for j in blocks[i])
    routes = {x:baseline(x, expanded_order) for x in range(1 << (n+1))}
    for x, p in full.items():
        q = [repeat(x)]
        for u, v in zip(p, p[1:]):
            for j in blocks[(u ^ v).bit_length()-1]:
                q.append(q[-1] ^ (1 << j))
        routes[repeat(x)] = q
    extra = 1 << (n+1)
    routes = (
        {x:p+[p[-1] ^ extra] for x,p in routes.items()} |
        {x:baseline(x, expanded_order + [n+1]) for x in range(extra,extra<<1)}
    )
    return check(n+2, routes, {repeat(x):repeat(y) ^ extra for x,y in target.items()})

def main():
    p = Path(__file__).with_name("szymanski-four-start-certificates.json")
    data = json.loads(p.read_text())
    expected = set()
    for n in range(2, 8):
        for c in itertools.combinations(range(1, 8), n):
            s = [0] + [sum((a >> i & 1) << j for j,a in enumerate(c)) for i in range(3)]
            if len(set(s)) == 4:
                expected.add("".join(map(str,c)))
    if set(data) != expected:
        raise ValueError("missing or extra normalized column cases")
    arcs = expanded_arcs = changed_paths = 0
    for key, c in sorted(data.items()):
        P = list(map(int,key))
        n = len(P)
        s = [0] + [sum((a >> i & 1) << j for j,a in enumerate(P)) for i in range(3)]
        if len(set(s)) != 4 or c["support"] != s:
            raise ValueError("wrong normalized support")
        F, order, paths = c["freed"], c["order"], c["paths"]
        if sorted(order) != list(range(n)) or len(F) != len(paths) or len(F) != len(set(F)) or not set(s) <= set(F):
            raise ValueError("wrong list of replaced paths")
        if len(F)>11 or not set(F) <= set(range(1 << n)):
            raise ValueError("freed start outside the cube")
        routes = {x:baseline(x,order) for x in range(1 << n)} | dict(zip(F,paths))
        target = {x:y ^ ((1 << n)-1) for x,y in zip(s, s[1:]+s[:1])}
        arcs += check(n, routes, target)
        expanded_arcs += expand_once(n, routes, target, order)
        changed_paths += len(F)
    print(f"PASS {len(expected)} normalized cases; {changed_paths} replacement paths; {arcs} compressed arcs; {expanded_arcs} lifted arcs")

if __name__ == "__main__":
    main()
