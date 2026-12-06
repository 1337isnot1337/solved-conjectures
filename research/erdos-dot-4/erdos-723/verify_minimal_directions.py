#!/usr/bin/env python3
"""Exact census for four specified directions in AG(2,8)."""
from itertools import combinations

Q = 8

def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 0b1011
    return z

def add(u, v):
    x, a = u
    y, b = v
    return x ^ y, a ^ b ^ (x & y)

def neg(u):
    x, a = u
    return x, x ^ a

def masks():
    rows = [[0]*Q for _ in range(4)]
    for x in range(Q):
        for y in range(Q):
            for i, z in enumerate((x, y, x ^ y, x ^ mul(2,y))):
                rows[i][z] |= 1 << (Q*x+y)
    return rows

def words(row,w):
    for p in combinations(range(Q), w):
        for m in combinations(sorted(set(range(Q))-set(p)),w):
            yield sum(row[j] for j in p+m), sum(row[j] for j in m), sum(1<<j for j in m)

def degree(mask):
    vals = [(mask>>j)&1 for j in range(Q)]
    for bit in (1,2,4):
        for j in range(Q):
            if j&bit:
                vals[j] ^= vals[j^bit]
    return max((j.bit_count() for j,c in enumerate(vals) if c),default=0)

def main():
    from collections import defaultdict, Counter
    rows = masks()
    for w in (2,3,4):
        a,b,c,d = (list(words(row,w)) for row in rows)
        tab = defaultdict(list)
        for x,y,g in a:
            for v,t,h in b:
                tab[add((x,y),(v,t))].append((g,h))
        stats = Counter()
        for x,y,g in c:
            for v,t,h in d:
                key = neg(add((x,y),(v,t)))
                if key not in tab:
                    continue
                for k,l in tab[key]:
                    stats[tuple(degree(i) for i in (k,l,g,h)) if w==4 else ()]+=1
        print(f'w={w}: {len(a)} words/direction; matching ordered words={sum(stats.values())}; degrees={dict(stats)}')
        if w < 4:
            assert not stats
        else:
            assert stats == {(1,1,1,1): 8*(Q-1)*(Q-3)}

if __name__=='__main__':
    main()
