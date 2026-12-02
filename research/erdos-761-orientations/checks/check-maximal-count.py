from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod


def orientations(edges):
    for signs in product(range(2), repeat=len(edges)):
        yield [(v, u) if b else (u, v) for (u, v), b in zip(edges, signs)]


def closure(n, arcs, vertices):
    paths = {x: set() for x in vertices}
    for x, y in arcs:
        if x in paths and y in paths:
            paths[x].add(y)
    for k in paths:
        for x in paths:
            if k in paths[x]:
                paths[x].update(paths[k])
    return paths


def is_dag(n, arcs, vertices):
    return all(x not in reach for x, reach in closure(n, arcs, vertices).items())


def brute(n, edges):
    vertices = set(range(n))
    subsets = [frozenset(i for i in vertices if mask >> i & 1) for mask in range(1 << n)]
    count = 0
    for arcs in orientations(edges):
        legal = {s for s in subsets if is_dag(n, arcs, s)}
        count += sum(vertices - a in legal and all(a | {b} not in legal for b in vertices - a) for a in legal)
    return Fraction(count, 2**len(edges))


def via_ideals(n, edges):
    vertices = set(range(n))
    value = Fraction(0)
    for mask in range(1 << n):
        a = {i for i in vertices if mask >> i & 1}
        b = vertices - a
        ea = [(u,v) for u,v in edges if {u,v} <= a]
        eb = [(u,v) for u,v in edges if {u,v} <= b]
        pb = Fraction(sum(is_dag(n,arcs,b) for arcs in orientations(eb)), 2**len(eb))
        for dag in orientations(ea):
            paths = closure(n,dag,a)
            if any(x in s for x,s in paths.items()):
                continue
            factors = []
            for v in b:
                neigh = [x for x in a if tuple(sorted((v,x))) in edges]
                ideals = 0
                for choice in product(range(2), repeat=len(neigh)):
                    chosen = {x for x, use in zip(neigh, choice) if use}
                    ideals += not any(paths[x] & chosen for x in set(neigh)-chosen)
                factors.append(1-Fraction(ideals,2**len(neigh)))
            value += pb * prod(factors) / 2**len(ea)
    return value


total = 0
for n in range(1,5):
    possible = list(combinations(range(n),2))
    for mask in range(1 << len(possible)):
        edges = {e for i,e in enumerate(possible) if mask >> i & 1}
        assert brute(n,edges) == via_ideals(n,edges), (n, edges)
        total += 1
print(total, 'labelled graphs passed')


def clique(n, maximal):
    return sum(Fraction(factorial(n),2**(comb(a,2)+comb(n-a,2))) *
               ((1-Fraction(a+1,2**a))**(n-a) if maximal else 1) for a in range(n+1))

for n in range(1,18):
    print(n,float(clique(n,True)),float(clique(n,False)))
print('Thresholds', [next(n for n in range(1,30) if clique(n,v)<1) for v in [True,False]])
