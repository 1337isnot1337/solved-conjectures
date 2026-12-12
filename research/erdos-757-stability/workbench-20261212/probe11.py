from collect import *
def cases11():
    with gzip.open("tight.gz","rt") as f:
        for row in f:
            if not row.startswith("CLASS"):continue
            n,m,t=map(int,re.findall(r'\d+',row)[:3])
            H=frozenset(frozenset(map(int,e.split('.'))) for e in row.split()[-m:])
            yield n,m,t,H
if __name__=="__main__":
    P=Counter();Q=Counter();S=Counter();T=Counter()
    for n,m,t,H in cases11():
        assert len(H)==m and len(de(H))==n
        c=len(list(co(H)));D=de(H)
        P[3*n+3*m+c-13*t]+=1
        if max(D.values())>3:continue
        Q[3*n+2*m-11*t,min(D.values())]+=1
        if min(D.values())==1:
            S[3*n+2*m-11*t,n,m,t]+=1
        T[n-m]+=1
    print(P.most_common(15),Q,T)
    print(sorted(S.items())[:30])
