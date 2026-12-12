from check33s import *

def compatible_shadows(H):
    B=boundary(H)
    t,T=covers(H)
    return {x: int(''.join('1' if c&x else '0' for c in T),2) for x in B}

def two(H):
    W=boundary(H)
    s=compatible_shadows(H)
    d=degree(H)
    x=max(d)<<1
    P={pq: s[p]|s[q] for pq in pairs(H,W) for p,q in [tuple(bits(pq))]}
    C=Counter()
    for a,b in combinations(P,2):
        T=P[a]&P[b]
        if a&b or not T:continue
        U=[v for v in W if d[v]+bool(v&(a|b))<=2 and not s[v]&T]
        C[len(U)]+=1
        if len(U)>=4 or len(U)==3 and any(d[v]==1 and not v&(a|b) for v in U):
            if not allowed(H+(a|x,b|x)):continue
            print('two',H,a,b,U); raise AssertionError
    return C

def fork(H):
    C=Counter()
    D=degree(H)
    for leaf in [x for x in D if D[x]==1]:
        e,=[e for e in H if e&leaf]
        for v in bits(e^leaf):
            if D[v]!=2: continue
            K=tuple(f for f in H if not f&v)
            if covers(K)[0]+1!=covers(H)[0]:continue
            W=boundary(K)
            s=compatible_shadows(K)
            for pq in pairs(K,W):
                p,q=bits(pq)
                Y=[y for y in W if not y&pq and not s[y]&(s[p]|s[q])]
                if not Y: continue
                C[len(Y),bool(s[p]&s[q]),degree(K)[Y[0]]]+=1
                if len(Y)>1 or not s[p]&s[q]:
                    print('fork',H,K,p,q,Y,degree(K));raise AssertionError
    return C
if __name__=='__main__':
    C1,C2=Counter(),Counter()
    for H in [*SMALL]+[H for f in (first_case,second_case) for H in f() if len(degree(H))==22]:
        C1.update(two(H))
        C2.update(fork(H))
        covers.cache_clear()
    print(C1,C2)
