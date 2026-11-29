"""Compare two unweighted matchings with direct enumeration of insertions."""
from collections import Counter
from itertools import product
from random import Random

from verify_alternating_spokes import shortage


def coupons(w, cyclic):
    gaps = set(range(1,len(w)+int(cyclic)))
    es = [i for i,v in enumerate(w) if v=="E"]
    us = [i for i,v in enumerate(w) if v=="U"]
    if cyclic:
        return [(1,gaps)] if not us and len(es)%2 else []
    if not es:
        return [(2,gaps)] if not us else []
    out = []
    if not us or es[0] < us[0]:
        out.append((1,{g for g in gaps if g<=es[0]}))
    if not us or es[-1] > us[-1]:
        out.append((1,{g for g in gaps if g>es[-1]}))
    return out


def optimized(components, allowed):
    if any(not a for a in allowed):
        return float("inf")
    items = [(c,v,gaps) for c,(w,cyclic) in enumerate(components)
             for v,gaps in coupons(w,cyclic)]
    graph = [[j for j,(c,v,gaps) in enumerate(items)
              if any((c,gap) in choices for gap in gaps)] for choices in allowed]
    matched = {}

    def augment(x, seen, only_two):
        for c in graph[x]:
            if c in seen or only_two and items[c][1]!=2:
                continue
            seen.add(c)
            if c not in matched or augment(matched[c],seen,only_two):
                matched[c] = x
                return True
        return False

    for x in range(len(graph)):
        augment(x,set(),True)
    heavy = len(matched)
    for x in range(len(graph)):
        if x not in matched.values():
            augment(x,set(),False)
    return len(allowed)-heavy-len(matched)


def literal(components, placement):
    counts = Counter(placement)
    value = -len(placement)
    for c,(w,cyclic) in enumerate(components):
        result = [x for i,v in enumerate(w,1)
                  for x in [v]+["U"]*counts[c,i]]
        value += shortage(result,cyclic)-shortage(w,cyclic)
    return value


def main():
    rng = Random(58312)
    cases = negative = 0
    for _ in range(5000):
        components = [(tuple(rng.choices("UOE",k=rng.randint(2,7))),rng.randrange(2)==1)
                      for _ in range(rng.randint(1,4))]
        all_edges = [(c,g) for c,(w,b) in enumerate(components)
                     for g in range(1,len(w)+b)]
        allowed = [set(rng.sample(all_edges,rng.randint(1,min(4,len(all_edges)))))
                   for _ in range(rng.randrange(7))]
        direct = min(literal(components,p) for p in product(*allowed))
        assert direct==optimized(components,allowed)
        negative += direct<0
        cases += 1
    assert optimized([("OEO",False)],[{(0,1)},{(0,2)}])==0
    assert optimized([("OO",False),("EE",False)],[{(0,1)},{(1,1)}])==0
    assert optimized([("OO",False),("OEO",False)],
                     [{(0,1),(1,1)},{(1,1)},{(1,2)}])==-1
    print(f"{cases:,} exact joint placement comparisons ({negative} negative optima)")


if __name__=="__main__":
    main()
