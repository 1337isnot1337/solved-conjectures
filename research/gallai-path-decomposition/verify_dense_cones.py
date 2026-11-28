#!/usr/bin/env python3
"""Check rooted Walecki constructions and exact cut replacement fixtures."""
from itertools import combinations
from random import Random
from verify_degree_two_contacts import covers, edges as path_edges, path_and_chord, walecki
from verify_treewidth_dp import direct


def even_clique(k, deleted):
    w = 2*k-1
    p = []
    for i in range(k):
        path = [i]
        for j in range(1,k):
            path.extend(((i-j)%(2*k),(i+j)%(2*k)))
        path.append((i-k)%(2*k))
        if tuple(sorted(path[:2])) in deleted:
            path = path[1:]
        if tuple(sorted(path[-2:])) in deleted:
            path = path[:-1]
        p.append(path)
    covers(p,set(combinations(range(2*k),2))-deleted)
    assert all(w in q for q in p)
    assert sum(w in (q[0],q[-1]) for q in p) == 1


def odd_clique(k, s, r):
    cycles = walecki(k)
    color = {uv: i for i,c in enumerate(cycles) for uv in path_edges(c)}
    L = k-s-r
    extra = [-1,*range(L)]
    selected = {color[uv]:uv for uv in path_edges(extra)}
    missing = set()
    for i in range(L,L+s):
        missing.add((i-1,i))
    c = (k+1)//2
    for i in range(k-r,k):
        missing.add((i-c,i-c+k))
    assert len(missing) == r+s
    cut = selected | {color[uv]:uv for uv in missing}
    assert len(cut) == k
    paths = [path_and_chord(C,cut[i]) for i,C in enumerate(cycles)] + [extra]
    covers(paths,set(combinations(range(-1,2*k),2))-missing)
    assert all(-1 in q for q in paths)
    assert sum(-1 in (q[0],q[-1]) for q in paths) == 2


def main():
    rng = Random(58377)
    even = single = mixed = arbitrary = 0
    for k in range(1,26):
        for _ in range(93):
            # All possible linear forests embed as retained runs in 0,...,2k-2.
            deleted = {(v,v+1) for v in range(2*k-2) if rng.randrange(2)}
            even_clique(k,deleted)
            even += 1
    for k in range(1,18):
        for s in range(k):
            odd_clique(k,s,0)
            single += 1
        for s in range((k+1)//2):
            for r in range(1,(k+1)//2-s):
                odd_clique(k,s,r)
                mixed += 1

    for _ in range(360):
        t = rng.randrange(1,6)
        large = set(combinations(range(1,t+1),2))
        if t%2:
            large -= {(u,u+1) for u in range(1,t) if rng.randrange(2)}
        else:
            L = rng.randrange(t//2)
            large -= {(u,u+1) for u in range(1,L+1)}
        small_n = rng.randrange(1,min(t,7-t)+1)
        small = {e for e in combinations(range(1+t,1+t+small_n),2) if rng.randrange(2)}
        m = t+small_n
        host = large|small|{(0,u) for u in range(1,m+1)}
        if len(host) <= 18:
            assert direct(sorted(host))[0] == (m+1)//2
            arbitrary += 1
    print(f"{even} linear-forest trims, {single} single paths, {mixed} mixed deletions")
    print(f"{arbitrary} exact covers with arbitrary secondary pieces")


if __name__ == "__main__":
    main()
