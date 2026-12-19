#!/usr/bin/env python3
"""Exact checks of the residue bound and low-carry fiber stability."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from verify_two_line_modular_words import plane, mul

def t_of(I,g):
    return tuple(sum(l in g for l in row) for row in I)

def all4():
    n,d,B=4,2,2
    I,L=plane(2,n)
    masks=[sum(1<<x for x in row) for row in L]
    codes=[u for u in range(1,1<<(n*n)) if all((u&v).bit_count()%2==0 for v in masks)]
    size=min(u.bit_count() for u in codes)
    assert size==n+2
    least=[u for u in codes if u.bit_count()==size]
    assert all((u&v).bit_count() in (0,2) for u in least for v in masks)
    print(f'AG(2,4), divisor 2: {len(codes)} nonzero binary codewords, '
          f'minimum mass {size}, all {len(least)} minima hyperovals.')
    for w in (1,2,3):
        F=defaultdict(set)
        for g in product(*(tuple(combinations(range(j*n,(j+1)*n),w)) for j in range(n+1))):
            t=t_of(I,{l for J in g for l in J})
            F[tuple(x%d for x in t)].add(tuple(x%n for x in t))
        bounded=0
        splits=0
        for r,S in F.items():
            M=(n*w*(n+1)-sum(r))//d
            if 2*M<=n+1:
                assert len(S)==1
            if M<B+n*((B+1)//2) and any(all(x<d for x in s) for s in S):
                assert len(S)==1
                bounded+=1
            splits+=len(S)>1
        print(f'AG(2,4), width {w}: {len(F)} fibers modulo 2, {splits} split '
              f'modulo 4; {bounded} satisfy the weighted representative test.')

def carry_check(I,L,g,d,M):
    n=len(I[0])-1
    B=n//d
    t=t_of(I,g)
    r=[v%d for v in t]
    k0=[(v-a)//d for v,a in zip(t,r)]
    assert sum(k0)==M and all(k%B==0 for k in k0)
    masks=[sum(1<<j for j in J) for J in I]
    assert B==2
    valid=Counter()
    old=[int(j in g) for j in range(len(L))]
    baseline=[sum(k0[x] for x in row) for row in L]
    for c in combinations_with_replacement(range(n*n),M):
        xor=0
        for x in c: xor^=masks[x]
        if xor: continue
        c=Counter(c)
        valid['line-divisible']+=1
        assert all(k%B==0 for k in c.values())
        f=[a+(sum(c[x] for x in row)-b)//B for a,b,row in zip(old,baseline,L)]
        if not set(f)<={0,1}: continue
        width=len(g)//(n+1)
        if any(sum(f[j*n:(j+1)*n])!=width for j in range(n+1)): continue
        assert t_of(I,{j for j,a in enumerate(f) if a})==tuple(a+d*c[x] for x,a in enumerate(r))
        valid['valid']+=1
    return dict(valid)

def special8():
    n,d=8,4
    I,L=plane(2,n)
    ell=n*n
    S=L[ell][:2]
    fixed={l for x in S for l in I[x] if l!=ell}|{ell,ell+1}
    A=carry_check(I,L,fixed,d,4)
    assert A=={'line-divisible':2080, 'valid':28}
    h={a*n+mul(a,a,2,n) for a in range(n)}|{n*n}
    th=t_of(I,h)
    assert set(th)=={0,2}
    X=th.index(0)
    star=h|set(I[X])
    C=carry_check(I,L,star,d,2)
    assert C=={'line-divisible':64, 'valid':28}
    print(f'AG(2,8), modulus 4 vs 8, width 2 fixed-line fiber: {A}.')
    print(f'AG(2,8), modulus 4 vs 8, width 2 star-type fiber, residual maximum 2: {C}.')

if __name__=='__main__':
    all4()
    special8()
