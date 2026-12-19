from fractions import Fraction
from itertools import combinations,product
from random import Random

rng=Random(48531)

def closure(p):
    for j in range(len(p)):
        for i in range(j):
            if p[j]>>i&1:
                p[j]|=p[i]
    return p

def ext(pred,lo=0):
    N=len(pred)
    def f(I,path):
        if len(path)==N:
            yield tuple(path)
            return
        for j in range(N):
            if I>>j&1==0 and not (pred[j]&~I):
                yield from f(I|1<<j,path+[lo+j])
    return list(f(0,[]))

def bal(L):
    E=len(L); n=len(L[0])
    if n<2:return Fraction(0)
    return max((Fraction(min(k,E-k),E) for x,y in combinations(L[0],2)
                for k in [sum(p.index(x)<p.index(y) for p in L)]),default=Fraction(0))

cnt=flips=half=0
for _ in range(100):
    sizes=[rng.randrange(1,4) for i in range(rng.randrange(2,6))]
    offsets=[sum(sizes[:i]) for i in range(len(sizes))]
    pred=[]; L=[]
    for i,(n,o) in enumerate(zip(sizes,offsets)):
        local=closure([sum(1<<h for h in range(j) if rng.randrange(3)==0) for j in range(n)])
        L.append(ext(local,o))
        pred.extend((b<<o)|(((1<<o)-1)&~(1<<(o-1)) if o and j==0 else (1<<o)-1) for j,b in enumerate(local))
    assert closure(pred.copy())==pred
    E=set(ext(pred))
    result=set()
    for orders in product(*L):
        x=[offsets[i]+sizes[i]-1 for i in range(len(sizes)-1)]
        y=offsets[1:]
        ends=[ends for i,ends in enumerate(zip(x,y)) if orders[i][-1]==ends[0] and orders[i+1][0]==ends[1]]
        for k in range(len(ends)+1):
            for S in combinations(ends,k):
                if len(set(t for a in S for t in a)) != 2*k:continue
                q=[x for p in orders for x in p]
                for u,v in S:
                    i=q.index(u);j=q.index(v)
                    q[i],q[j]=q[j],q[i]
                assert tuple(q) not in result
                result.add(tuple(q))
    assert result==E
    for i in range(1,len(sizes)):
        a,b=offsets[i]-1,offsets[i]
        assert 2*sum(p.index(b)<p.index(a) for p in E)<=len(E)
        flips+=1
    for i,L_i in enumerate(L):
        n,o=sizes[i],offsets[i]
        conditioning=[p for p in L_i if i==0 or p[0]==o]
        for x,y in combinations(range(o,o+n),2):
            if 2*sum(p.index(x)<p.index(y) for p in L_i)==len(L_i) and 2*sum(p.index(x)<p.index(y) for p in conditioning)==len(conditioning):
                assert bal(list(E))>=Fraction(1,3)
                half+=1
    cnt+=len(E)
print(f"PASS 100 block-chain posets, {cnt} exact extensions, {flips} seam probability bounds, {half} half-side consequences")
