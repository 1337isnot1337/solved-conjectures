from wprobe import *
from pot import twin,cases11
from collections import Counter
def Hlist(maxv):
    for n,m,t,H in cases11():
        k=5*n+3*m+2-18*t
        if k<=maxv and not twin(H):
            yield n,m,t,k,tuple(sorted(sum(1<<i for i in e) for e in H))
if __name__=='__main__':
 A=Counter();B=Counter()
 for n,m,t,k,H in Hlist(1):
    D=degree(H)
    s=shad(H)[2]
    P={tuple(sorted((D[x],D[y]))) for x,y in combinations(D,2) if not s[x]&s[y]}
    Q={tuple(sorted((D[x],D[y]))) for x,y in combinations(D,2) if not s[x]&s[y] and not any(x&e and y&e for e in H)}
    A[(k,n,min(D.values()),max(D.values()),tuple(sorted(P)),tuple(sorted(Q)))]+=1
    if n<=17 or min(D.values())==1:
        for x in D:
            if D[x]<3:continue
            R=tuple(e for e in H if not e&x)
            U=degree(R)
            B[(k,n,D[x],n-1-len(U),min(U.values()),len(U)-len(R),max(U.values()))]+=1
    covers.cache_clear()
 print(A);print(B)
