from itertools import combinations,chain,product
from collections import Counter,defaultdict
from functools import cache
import gzip,re,pickle
def de(E):return Counter(chain.from_iterable(E))
def co(E):
    E=set(E)
    while E:
        C={E.pop()}
        while any(any(x&y for y in C) for x in E):
            C|={x for x in E if any(x&y for y in C)}
            E-=C
        yield frozenset(C)
def getcases(n,H,t):
    @cache
    def df(E):
        if not E:return 0
        e=next(iter(E)); E=E-{e}
        return min([df(E)+1]+[df(E-{f}) for f in E if e&f])
    m=len(H); v=m-2*t
    U=[x for x,d in de(H).items() if d==3]
    for h in range(min(m//3,len(U)),max(v-1,-1),-1):
        got=False
        for I in combinations(U,h):
            I=frozenset(I)
            R=frozenset(e for e in H if not I&e)
            if len(R)!=m-3*h or h-df(R)!=v:continue
            D=frozenset(e for e in R if df(R-{e})<h-v)
            A=frozenset(e for e in R-D if any(e&f for f in D))
            C=R-A-D
            got=True
            yield n,t,H,I,tuple(co(D)),A,C
        if got:break
def cases():
    with gzip.open('tight.gz','rt') as f:
        for row in f:
            if not row.startswith('CLASS'):continue
            n,m,t=map(int,re.findall(r'\d+',row)[:3])
            H=frozenset(frozenset(map(int,e.split('.'))) for e in row.split()[-m:])
            if max(de(H).values())<=3:yield from getcases(n,H,t)
if __name__=="__main__":
    L=list(cases());pickle.dump(L,open("cases","wb"))
    print(len(L)); print(Counter((len(I),tuple(sorted(len(k)for k in K)),len(A),len(C)) for n,t,H,I,K,A,C in L).most_common(24))
