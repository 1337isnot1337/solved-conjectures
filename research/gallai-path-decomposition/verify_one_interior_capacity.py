"""Check exact component increments and shared capacity across a bridge."""
from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random

from verify_alternating_spokes import edges_of, shortage
from verify_cycle_chains import glue
from verify_pseudoforests import forest_paths, verify


def delta(w, gaps, cyclic):
    j = len(gaps)
    if not j:
        return 0
    if cyclic:
        return 2*j - (w.count("E")%2 if "U" not in w else 0)
    lo, hi = min(gaps), max(gaps)
    b_after = int("E" in w[:lo]) + int("E" in w[hi:])
    if "U" not in w:
        return 2*(j-1)+b_after
    first, last = w.index("U"), len(w)-1-w[::-1].index("U")
    b_before = int("E" in w[:first])+int("E" in w[last+1:])
    b_after = int("E" in w[:min(first,lo)])+int("E" in w[max(last+1,hi):])
    return 2*j+b_after-b_before


def check_words():
    count = 0
    for n in range(2,8):
        for w in product("UOE", repeat=n):
            for cyclic in (False,True):
                for j in range(4):
                    for gaps in combinations_with_replacement(range(1,n+cyclic),j):
                        marks = Counter(gaps)
                        result = [x for i,v in enumerate(w,1)
                                  for x in [v]+["U"]*marks[i]]
                        assert shortage(result,cyclic)-shortage(w,cyclic)==delta(w,gaps,cyclic)
                        count+=1
    for a,b in product("UOE",repeat=2):
        for j in range(11):
            w = [a]+["U"]*j+[b]
            assert (shortage(w,False) <= w.count("U")) == (j <= (a,b).count("O"))
    return count


def geometry(n, j, rng):
    assert n>=1
    counter = 2*n
    parts = [[2*i,2*i+1] for i in range(n)]
    edges = set(e for p in parts for e in edges_of(p))
    forest = [(2*i+1,2*(i+1)) for i in range(n-1)]
    ts = ["O"]*counter
    positions = [(i,k) for i in range(n) for k in (0,1)]
    rng.shuffle(positions)
    # Both insertions use distinct anchors, possibly on different local paths.
    for i,k in positions[:j]:
        anchor = 2*i+k
        m,c = counter,counter+1
        counter+=2
        ts.extend("UO")
        p_index = next(h for h,p in enumerate(parts) if anchor in (p[0],p[-1]))
        old = parts[p_index]
        if old[-1]!=anchor:
            old = old[::-1]
        parts[p_index:p_index+1] = [old+[m],[anchor,c,m]]
        edges.update(edges_of([anchor,c,m,anchor]))
    fs, deg = forest_paths(counter,forest)
    paths,ns = glue(fs,parts,deg)
    verify(ts,edges | set(map(frozenset,forest)),paths)
    assert ns==2*(n-1)
    return len(paths),ns


def main():
    print(f"{check_words():,} marked-word checks")
    rng=Random(58311)
    print("forced two local anchors across a bridge:",geometry(2,2,Random(2)))
    p = s = 0
    for _ in range(3500):
        a,b=geometry(rng.randint(1,12),rng.randrange(3),rng)
        p+=a
        s+=b
    print(f"3,500 systems, {p:,} paths and {s:,} bridge joins")


if __name__=="__main__":
    main()
