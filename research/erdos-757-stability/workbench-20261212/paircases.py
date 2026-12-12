from probe11 import *
def paired(n,m,t,H):
    r=m-2*t
    U=[v for v,d in de(H).items() if d==3]
    @cache
    def pm(E):
        if not E:return True
        a=next(iter(E));E=E-{a}
        return any((a&b) and pm(E-{b}) for b in E)
    if r<0:return
    for I in combinations(U,r):
        I=frozenset(I)
        S=frozenset(e for e in H if not e&I)
        if len(S)!=m-3*r:continue
        if not pm(S):continue
        D=de(S); g=sum(d==3 for d in D.values());u=sum(d==1 for d in D.values())
        z=n-len(D)-r
        yield g,u,z,len(S),I
if __name__=='__main__':
    P=Counter();Q=Counter()
    for n,m,t,H in cases11():
        if max(de(H).values())>3:continue
        A=list(paired(n,m,t,H))
        if not A:continue
        G=min(A); g,u,z,s,I=G
        P[(n,m,t,g-s//2,u,z)]+=1
        Q[n,m,t,min((g-s//2-u-2*z)for g,u,z,s,_ in A)]+=1
    for T in (P,Q):
        print(sorted(T.items(),key=lambda c:-c[0][3])[:14])
