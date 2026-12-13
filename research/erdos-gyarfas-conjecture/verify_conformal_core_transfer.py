#!/usr/bin/env python3
"""Physical checks of capped matching transfer and flux parity."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm
from random import Random


def capped(n):
    return min(2, n)


def masks(n):
    return range(1 << n)


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def sign(p):
    return sum(a > b for a,b in combinations(p,2)) % 2


def seam(e, x, y):
    a,b=bits(x),bits(y)
    if len(a)!=len(b):
        return []
    return [b1 for b1 in permutations(b) if all(v in e[u] for u,v in zip(a,b1))]


def table(e):
    return [[capped(len(seam(e,x,y))) for y in masks(len(e))] for x in masks(len(e))]


def capped_brute(adj, alive_l, alive_r):
    if len(alive_l)!=len(alive_r):
        return 0

    @lru_cache(None)
    def recurse(left,right):
        if not left:
            return 1
        v=min(left,key=lambda v:len(adj[v]&right))
        ans=0
        for u in adj[v]&right:
            ans += recurse(left-{v},right-{u})
            if ans>=2:
                return 2
        return ans

    return recurse(frozenset(alive_l),frozenset(alive_r))


def idx(level,label,color,w):
    return 2*(level*w+label)+color


def make_packet(w,r,e,rng):
    # Level r is a finite H proxy. Its vertices can match inside H or to seams.
    g=[set() for _ in range(2*w*(r+1))]
    def add(a,b):
        g[a].add(b)
        g[b].add(a)
    for x in range(w):
        for i in range(r):
            add(idx(i,x,0,w),idx(i,x,1,w))
            if i<r-1:
                for y in e[x]:
                    add(idx(i,x,0,w),idx(i+1,y,1,w))
        for y in range(w):
            if rng.randrange(3)!=0:
                add(idx(r,x,0,w),idx(r,y,1,w))
    for x in range(w):
        for y in rng.sample(range(w),rng.randrange(1,min(w,2)+1)):
            add(idx(r,x,0,w),idx(0,y,1,w))
        for y in rng.sample(range(w),rng.randrange(1,min(w,2)+1)):
            add(idx(r,x,1,w),idx(r-1,y,0,w))
    return g


def boundary_from_H(w,r,g,alive):
    H={v for v in alive if v//(2*w)==r}
    ans=Counter()
    def go(todo, used, A, B):
        if not todo:
            ans[A,B]=capped(ans[A,B]+1)
            return
        x=min(todo)
        for y in (g[x]&alive)-used:
            if y in H and y not in todo:
                continue
            if y in H:
                go(todo-{x,y},used|{x,y},A,B)
            else:
                i,c=divmod(y,2)
                lev,label=divmod(i,w)
                assert (lev==0 and c==1) or (lev==r-1 and c==0)
                go(todo-{x},used|{x,y},A|(1<<label if c else 0),B|(1<<label if not c else 0))
    go(H,set(),0,0)
    return ans


def transfer(w,r,C,g,alive):
    sides = [[sum(1<<j for j in range(w) if idx(i,j,c,w) in alive)
              for c in (0,1)] for i in range(r)]
    total=0
    for (A,B),ways in boundary_from_H(w,r,g,alive).items():
        dp={A:ways}
        for i,(L,R) in enumerate(sides):
            nxt=Counter()
            for A1,count in dp.items():
                if A1 & ~R:
                    continue
                unmatched=R & ~A1
                if unmatched & ~L:
                    continue
                Q=L & ~unmatched
                if i==r-1:
                    if Q==B:
                        total=capped(total+count)
                else:
                    for I2,c in enumerate(C[Q]):
                        if c:
                            nxt[I2]=capped(nxt[I2]+c*count)
            dp=nxt
    return total


def seam_sign_test(e):
    cases=flex=0
    for A in masks(len(e)):
        for B in masks(len(e)):
            ps=seam(e,A,B)
            if not ps:
                continue
            possibles={sign(p) for p in ps}
            aa,bb=bits(A),bits(B)
            g={(0,a):{(1,b) for b in e[a] if b in bb} for a in aa}
            g.update({(1,b):{(0,a) for a in aa if b in e[a]} for b in bb})
            rem=set(g)
            predicted={sign(ps[0])}
            while rem:
                v=min(rem)
                comp={v}
                q=[v]
                for x in q:
                    for y in g[x]-comp:
                        comp.add(y)
                        q.append(y)
                if all(len(g[x])==2 for x in comp) and len(comp)%4==0:
                    predicted={0,1}
                rem-=comp
            assert possibles==predicted
            cases+=1
            flex+=len(possibles)==2
    return cases,flex


def multiply(A,B):
    return [[capped(sum(A[i][k]*B[k][j] for k in range(len(A))))
             for j in range(len(A))] for i in range(len(A))]


def period_bound(C,first):
    w=len(first)
    cyc=set(range(w))
    p=1
    while cyc:
        u=min(cyc)
        v=u
        k=0
        while v in cyc:
            cyc.remove(v)
            v=first[v]
            k+=1
        assert v==u
        p=lcm(p,k)
    I=[[int(i==j) for j in range(len(C))] for i in range(len(C))]
    power=[I]
    for i in range(p+10):
        power.append(multiply(power[-1],C))
    for i in range(9):
        assert all(a<=b for rr,ss in zip(power[i],power[i+p]) for a,b in zip(rr,ss))
    assert all(power[p][i][i]>=1 for i in range(len(C)))
    return p


def main():
    rng=Random(20261213)
    counts=Counter()
    seam_cases=seam_flex=0
    for j in range(25):
        w=rng.randrange(2,5)
        order=list(range(w))
        first=order[:]
        rng.shuffle(first)
        while True:
            second=order[:]
            rng.shuffle(second)
            if all(a!=b for a,b in zip(first,second)):
                break
        e=[{a,b} for a,b in zip(first,second)]
        C=table(e)
        period_bound(C,first)
        n,f=seam_sign_test(e)
        seam_cases+=n
        seam_flex+=f
        for r in range(2,6):
            g=make_packet(w,r,e,rng)
            for _ in range(8):
                alive=set(range(len(g)))
                nex=rng.randrange(5)
                alive-=set(rng.sample(sorted(alive),nex))
                want=capped_brute(g,{v for v in alive if v%2==0},{v for v in alive if v%2})
                got=transfer(w,r,C,g,alive)
                assert got==want,(w,r,alive,got,want)
                counts[got]+=1
    assert set(counts)=={0,1,2} and seam_flex
    print(f"{sum(counts.values())} physical matching/deletion transfers {dict(sorted(counts.items()))}; "
          f"{seam_cases} feasible seam states, {seam_flex} sign-flexible; 25 padding periods")


if __name__=="__main__":
    main()
