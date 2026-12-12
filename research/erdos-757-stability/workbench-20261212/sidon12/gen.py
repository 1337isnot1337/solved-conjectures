from chktwo import *
from functools import reduce
from operator import or_

def glues(A,B):
    X=next(x for x in degree(A) if degree(A)[x]==1)
    limit=max(degree(A)).bit_length()
    a=reduce(or_,(c for c in covers(A)[1] if c&X))
    for y in boundary(B):
        if not any(incompatible(B,y,r) for r in boundary(B)): continue
        off=lambda e: ((e&~y)<<limit)|(X if e&y else 0)
        H=A+tuple(off(e) for e in B)
        b=off(reduce(or_,(c for c in covers(B)[1] if c&y)))
        W=[v for v in boundary(H) if not v&(a|b)]
        z=max(degree(H))<<1
        u,v=2*z,4*z
        for P,Q in combinations(pairs(H,W),2):
            J=H+(z|u|v,u|P,v|Q)
            if allowed(J):yield J

def stars(A,B):
    z=1<<(max(degree(A)).bit_length()+max(degree(B)).bit_length())
    x=2*z
    n=max(degree(A)).bit_length()
    for y,a,b in permutations(boundary(A),3):
        if a>b or not incompatible(A,y,a) or not incompatible(A,y,b):continue
        for c,d in permutations(boundary(B),2):
            if not incompatible(B,c,d):continue
            J=A+shift(B,n)+(z|x|y,x|a|(c<<n),x|b|(d<<n))
            if allowed(J):yield J

def normalize(H):
    table={x:1<<k for k,x in enumerate(sorted(degree(H)))}
    return tuple(sum(table[x] for x in bits(e)) for e in H)

def parts():
    yield 'S',SMALL[0]
    # Z
    for H in [normalize(J) for A in SMALL[1:] for B in SMALL[1:] for J in stars(A,B)]:
        yield 'X',H
        x,z,y=sorted((z for z in bits(H[-3])),reverse=True)
        K=H[:-3]+(H[-3]^z|z,H[-2]^x|z,H[-1])
        assert allowed(K)
        yield 'Z',K
    for H in [normalize(J) for A in SMALL[1:] for B in SMALL[1:] for J in glues(A,B)]:
        yield 'Y',H

def gen():
    for family,H in parts():
      for order in range(2):
        if order and family=='Z': continue
        for G in SMALL[1:]:
          A,B=(H,G) if order else (G,H)
          for f in (stars,glues):
            for J in f(A,B):
              yield (family,order,f.__name__),normalize(J)
      covers.cache_clear()
if __name__=='__main__':
    C=Counter()
    for a,H in parts():
        T=covers(H)
        C[a,len(degree(H)),T[0],len(boundary(H)),sum(t==1 for t in degree(H).values()),sum(1 for p,q in combinations(boundary(H),2) if incompatible(H,p,q))]+=1
    print(C)
    print(Counter(key for key,H in gen()))

