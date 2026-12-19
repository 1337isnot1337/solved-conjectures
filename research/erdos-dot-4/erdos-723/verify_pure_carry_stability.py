#!/usr/bin/env python3
"""Exact integer sanity checks and exhaustive AG(2,4) reference test."""
from itertools import combinations, product
from collections import defaultdict, Counter
from verify_two_line_modular_words import plane

def check_bounds(limit):
    total=0
    for n in range(4,limit+1):
        for d in range(2,n//2+1):
            if n%d:
                continue
            B=n//d
            total+=1
            # Numerator n times the nonnegative quadratic in the note.
            assert all((n+1)*w*(w+2-d-n)+n*n*(d-1)<0
                       for w in range((n+1)//2,n-1))
            if B>=3:
                assert all(s*(2*n+1-s)>2*(d-1)*(n+1)
                           for s in range((n+3)//2,n))
    print(f'Checked both integer inequality branches through order {limit}, '
          f'{total} exact (n,d) pairs.')

def ag4():
    n,d=4,2
    I,_=plane(2,n)
    for w in (1,2,3,4):
        F=defaultdict(set)
        pure=Counter()
        options=[list(combinations(range(j*n,(j+1)*n),w)) for j in range(n+1)]
        for g in product(*options):
            g={l for J in g for l in J}
            t=tuple(sum(l in g for l in row) for row in I)
            r=tuple(v%d for v in t)
            F[r].add(tuple(v%n for v in t))
            if any(v-a not in (0,n) for v,a in zip(t,r)):
                continue
            s=sum(v>=n for v in t)
            if s>=n:
                assert w in (n-1,n)
                if w==n-1:
                    assert min(t)==0 and t.count(0)==1
            pure[r,s]+=1
        assert all(len(F[r])==1 or n//2+1<=s<n for r,s in pure)
        print(f'AG(2,4), width {w}: {sum(pure.values())} pure references; '
              f'{sum(c for (r,s),c in pure.items() if len(F[r])>1)} split.')

if __name__=='__main__':
    check_bounds(500)
    ag4()
