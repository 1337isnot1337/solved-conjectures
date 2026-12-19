#!/usr/bin/env python3
"""Exact Heawood replay for one suppression and four disjoint short stars."""
from collections import Counter, deque
from itertools import combinations, product

# Fano plane via the cyclic difference set {0,1,3}.
V = range(14)
E = tuple((p, 7+l) for p in range(7) for l in range(7)
          if (p-l) % 7 in (0,1,3))
inc = {v: tuple(k for k, e in enumerate(E) if v in e) for v in V}

def is_cut(neg):
    color={0:0}
    q=deque([0])
    while q:
        v=q.popleft()
        for k in inc[v]:
            a,b=E[k]
            w=b if v==a else a
            c=color[v] ^ (k in neg)
            if w not in color:
                color[w]=c; q.append(w)
            elif color[w]!=c:
                return False
    assert len(color)==14
    return True


def run():
    tested=Counter()
    found=[]
    for i,j in product(range(len(E)),repeat=2):
        if set(E[i])&set(E[j]):continue
        for Y in E[i]:
            P=next(v for v in E[i] if v!=Y)
            Q,R=E[j]
            for k in inc[Y]:
                if k==i:continue
                for a,b in product(inc[Q],inc[R]):
                    if a==j or b==j:continue
                    neg={i}
                    for e in (k,a,b):neg.symmetric_difference_update({e})
                    tested['BT']+=1
                    if is_cut(neg):found.append((E[i],Y,E[j],[(E[x]) for x in neg]))
    print(tested, 'cuts:',len(found))
    assert tested['BT']==5376 and not found
run()
