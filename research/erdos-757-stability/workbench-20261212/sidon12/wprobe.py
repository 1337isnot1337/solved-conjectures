from check_thirty_three import *
from pot import twin,cases11
def twinF(H):
    return twin(frozenset(frozenset(bits(e)) for e in H))
def allPair(H):
    return [p|q for p,q in combinations(degree(H),2) if not any(p&e and q&e for e in H)]
def hard(H,all_points=True):
    v=degree(H)
    P=allPair(H) if all_points else list(pairs(H,boundary(H)))
    t,U=covers(H)
    return [v,P,U]
def shad(H):
    V,P,U=hard(H)
    U=sorted(U)
    s={x: int(''.join('1' if c&x else '0' for c in U),2) for x in V}
    return V,P,s
def z1(H):
    v,P,s=shad(H)
    mask={p:s[a]|s[b] for p in P for a,b in [tuple(bits(p))]}
    L=Counter()
    for e,f in combinations(P,2):
        if e&f:continue
        I=mask[e]&mask[f]
        if not I:continue
        W=[x for x in s if not s[x]&I]
        if len(W)>=2 and (len(W)>=3 or any(v[x]==1 for x in W)):
            L[len(W)]+=1
            if not globals().get('zz'):
                globals()['zz']=True
                print('extra',H,e,f,W)
    return L
def s0(H):
    D,P,s=shad(H)
    mask={p:s[a]|s[b] for p in P for a,b in [tuple(bits(p))]}
    L=Counter()
    for e,f in combinations(P,2):
        if e&f:continue
        I=mask[e]&mask[f]
        if not I: continue
        W=[x for x in s if not s[x]&I]
        if W:L[len(W)]+=1
    return L
if __name__=='__main__':
    S=Counter();C=Counter()
    for n,m,t,H in cases11():
        z=5*n+3*m+2-18*t
        if z>1 or twin(H):continue
        E=tuple(sum(1<<i for i in e) for e in H)
        c=(s0 if z==0 else z1)(E)
        C[n]+=1;S[n,'u',tuple(sorted(c.items()))]+=1
        covers.cache_clear()
    print(S,C)
