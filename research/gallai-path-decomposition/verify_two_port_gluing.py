#!/usr/bin/env python3
"""Compare the two-port formula with direct path-piece concatenation."""
from functools import lru_cache
from itertools import permutations, product
from random import Random


def matching(L,R,compatible):
    taken={}

    def go(a,seen):
        for b in R:
            if b in seen or not compatible(a,b):
                continue
            seen.add(b)
            if b not in taken or go(taken[b],seen):
                taken[b]=a
                return True
        return False

    return sum(go(a,set()) for a in L)


def kind(P):
    ends={P[0],P[-1]} & {0,1}
    if ends=={0,1}:
        return 'T'
    if not ends:
        return '-'
    a=ends.pop()
    return str(a)+str(int(1-a in P))


def formula(P,Q):
    groups=[]
    caps=[]
    for paths in (P,Q):
        g={k:[] for k in ('00','01','10','11','T','-')}
        for i,path in enumerate(paths):
            g[kind(path)].append(i)
        groups.append(g)
        caps.append(matching(g['00'],g['10'],lambda i,j:not (set(paths[i])&set(paths[j]))))
    best=0
    for x,y in product(range(min(len(groups[0]['T']),caps[1])+1),
                       range(min(len(groups[1]['T']),caps[0])+1)):
        inv=[]
        for g,C,E in [(groups[0],x,y),(groups[1],y,x)]:
            inv.append([k for k in g for _ in g[k][C if k=='T' else E if k in ('00','10') else 0:]])

        def compat(a,b):
            for p in ('0','1'):
                is_end=lambda t:t=='T' or t.startswith(p)
                if is_end(a) and is_end(b) and (a==p+'0' or b==p+'0'):
                    return True
            return False

        L,R=inv
        best=max(best,2*x+2*y+matching(range(len(L)),range(len(R)),lambda a,b:compat(L[a],R[b])))
    return best


def exact(P,Q):
    parts=P+Q
    n=len(parts)
    tiles=[set([1<<i]) for i in range(n)]
    for size in (2,3):
        for names in permutations(range(n),size):
            if any((a<len(P))==(b<len(P)) for a,b in zip(names,names[1:])):
                continue
            for options in product((False,True),repeat=size):
                seq=[parts[i][::-1] if rev else parts[i] for i,rev in zip(names,options)]
                if any(a[-1]!=b[0] for a,b in zip(seq,seq[1:])):
                    continue
                path=seq[0]+sum((p[1:] for p in seq[1:]),())
                if len(path)==len(set(path)):
                    mask=sum(1<<i for i in names)
                    for i in names:
                        tiles[i].add(mask)

    @lru_cache(None)
    def go(S):
        if not S:
            return 0
        i=(S&-S).bit_length()-1
        return 1+min(go(S^T) for T in tiles[i] if S&T==T)
    return n-go((1<<n)-1)


def random_side(rng,A,forbid_uv):
    E=set([(0,1)]) if forbid_uv else set()
    out=[]
    for _ in range(rng.randrange(1,6)):
        P=tuple(rng.sample(A,rng.randrange(2,len(A)+1)))
        edges={tuple(sorted(e)) for e in zip(P,P[1:])}
        if not (E&edges):
            E|=edges
            out.append(P)
    return out


def main():
    P=[(0,2,1)]
    Qa=[(0,3,5),(1,4,6),(5,6)]
    Qb=[(0,3,5),(1,4,5,6),(3,4)]
    assert formula(P,Qa)==exact(P,Qa)==2
    assert formula(P,Qb)==exact(P,Qb)==1
    rng=Random(583)
    for _ in range(2000):
        P=random_side(rng,[0,1,2,3,4,5],False)
        Q=random_side(rng,[0,1,6,7,8,9],True)
        assert formula(P,Q)==exact(P,Q)
    print("Checked 2,002 two-port splice instances against direct concatenation")


if __name__=='__main__':
    main()
