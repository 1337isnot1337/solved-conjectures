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


TYPES=('00','01','10','11','T')


def compat(a,b):
    return any((a=='T' or a.startswith(p)) and (b=='T' or b.startswith(p))
               and (a==p+'0' or b==p+'0') for p in ('0','1'))


NEIGHBORS=tuple(tuple(j for j,b in enumerate(TYPES) if compat(a,b)) for a in TYPES)


def residual(A,B,x,y):
    # Counts ('00','01','10','11','T'); x centers on A, y on B.
    return ([A[0]-y,A[1],A[2]-y,A[3],A[4]-x],
            [B[0]-x,B[1],B[2]-x,B[3],B[4]-y])


def cut_match(L,R):
    best=sum(L)
    for mask in range(32):
        inside=[i for i in range(5) if mask>>i&1]
        nbr={j for i in inside for j in NEIGHBORS[i]}
        best=min(best,sum(L[i] for i in range(5) if not (mask>>i&1))
                      +sum(R[j] for j in nbr))
    return best



def nine_cuts(L,R):
    a,c,b,d,t=L
    A,C,B,D,T=R
    return min(a+b+c+d+t, A+B+C+D+T,
               a+b+d+t+A, a+b+c+t+B,
               b+d+t+A+C+T, a+c+t+B+D+T,
               a+b+A+B, b+A+B+C+T, a+A+B+D+T)

def profile_formula(A,B,ba,bb):
    x,y=min(A[4],bb),min(B[4],ba)
    L,R=residual(A,B,x,y)
    assert nine_cuts(L,R)==cut_match(L,R)
    return 2*(x+y)+nine_cuts(L,R)


def profile_reference(A,B,ba,bb):
    best=0
    for x,y in product(range(min(A[4],bb)+1),range(min(B[4],ba)+1)):
        L,R=(tuple(k for k,n in zip(TYPES,row) for _ in range(n))
             for row in residual(A,B,x,y))
        best=max(best,2*(x+y)+matching(range(len(L)),range(len(R)),
                                      lambda a,b:compat(L[a],R[b])))
    return best


def formula(P,Q):
    groups=[]
    caps=[]
    for paths in (P,Q):
        g={k:[] for k in ('00','01','10','11','T','-')}
        for i,path in enumerate(paths):
            g[kind(path)].append(i)
        groups.append(g)
        caps.append(matching(g['00'],g['10'],lambda i,j:not (set(paths[i])&set(paths[j]))))
    A,B=([len(g[k]) for k in TYPES] for g in groups)
    return profile_formula(A,B,*caps)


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
    # A maximum old matching loses all 3 edges after the chosen deletion;
    # the old partner of the center restores one edge at port 0.
    A=[(0,2,1),(0,3,1,4),(1,5,0,6)]
    B=[(0,7),(0,8),(1,9),(7,9)]
    assert formula(A,B)==exact(A,B)==3
    old=((0,1),(1,0),(2,2)) # (left index, right index)
    assert all(compat(kind(A[i]),kind(B[j])) for i,j in old)
    assert all(i==0 or j in (0,2) for i,j in old)
    assert compat(kind(A[1]),kind(B[1]))
    # Both sides are optimal local C4 partitions, yet all pieces are T.
    A=[(0,2,1),(0,3,1)]
    B=[(0,4,1),(0,5,1)]
    assert formula(A,B)==exact(A,B)==0
    redrawn=[(2,0,3,1,4),(4,0,5,1,2)]
    edges=lambda P:sorted(tuple(sorted((a,b))) for p in P for a,b in zip(p,p[1:]))
    assert all(len(p)==len(set(p)) for p in redrawn)
    assert edges(A+B)==edges(redrawn)
    # Verify every residual profile with counts from zero through two.
    profiles=list(product(range(3),repeat=5))
    for L in profiles:
        for R in profiles:
            assert nine_cuts(L,R)==cut_match(L,R)
    rng=Random(583)
    for _ in range(12000):
        A,B=([rng.randrange(7) for _ in TYPES] for _ in range(2))
        ba,bb=rng.randrange(min(A[0],A[2])+1),rng.randrange(min(B[0],B[2])+1)
        assert profile_formula(A,B,ba,bb)==profile_reference(A,B,ba,bb)
    for _ in range(5000):
        P=random_side(rng,[0,1,2,3,4,5],False)
        Q=random_side(rng,[0,1,6,7,8,9],True)
        assert formula(P,Q)==exact(P,Q)
    print("Checked 59,049 nine-cut profiles, 12,000 triple profiles, and 5,004 direct splice instances")


if __name__=='__main__':
    main()
