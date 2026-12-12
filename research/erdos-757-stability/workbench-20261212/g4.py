from itertools import combinations,product
from collections import Counter
from functools import cache

def rows():
    masks=sorted(range(1,15),key=lambda k:(-k.bit_count(),k))
    def gen(c,A,s):
        if max(c)==0:
            if sum(a.bit_count()==3 for a in A)<=4:yield A
            return
        if s>=len(masks):return
        m=masks[s]
        t=min(c[i] for i in range(4) if m>>i&1)
        for r in range(t+1):
            H=[b-r*(m>>i&1) for i,b in enumerate(c)]
            if any(h and not any(l>>i&1 for l in masks[s+1:]) for i,h in enumerate(H)):continue
            yield from gen(H,A+(m,)*r,s+1)
    yield from gen([4]*4,(),0)

def match(a,b,c,d):
    return (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))
def combs():
    for A in rows():
        n=len(A)
        idx=[tuple(i for i,a in enumerate(A) if a>>k&1) for k in range(4)]
        if min(sum((A[i]>>l)&1 for i in idx[k]) for k,l in combinations(range(4),2))<1:continue
        for M in product(*(match(*z) for z in idx)):
            pairs={p for u in M for p in u}
            if len(pairs)<8:continue
            G=[[i+4,j+4,k] for k in range(4) for i,j in M[k]]
            cand=[]
            for tri in combinations(range(4),3):
                ok=False
                for x in tri:
                    y,z=[i for i in tri if i!=x]
                    P,Q=M[x]
                    for a in M[y]:
                        for b in M[z]:
                            if sorted(a+b)==sorted(P+Q):ok=True
                if ok:
                    cand.append([()])
                    continue
                C=[]
                for i,a in enumerate(A):
                    if a!=sum(1<<k for k in tri):continue
                    L=tuple(sorted(sum(p)-i for k in tri for p in M[k] if i in p))
                    if any(p in pairs for p in combinations(L,2)):continue
                    if any(A[j].bit_count()>2 for j in L):continue
                    C.append(tuple(x+4 for x in L))
                cand.append(C+[None])
            for C in product(*cand):
                if C.count(None)>1:continue
                E=tuple(sum(1<<j for j in e) for e in G+list(set(t for t in C if t)))
                if not admissible(E):continue
                yield E,C,M,A

def bits(i):
    while i:
        b=i&-i
        yield b
        i-=b

def admissible(E):
    D=Counter(x for e in E for x in bits(e))
    if max(D.values())>3:return False
    if any((a&b).bit_count()>=2 for a,b in combinations(E,2)):return False
    for x,d in D.items():
        if d!=3:continue
        P=[e^x for e in E if e&x]
        for a in product(*(bits(e) for e in P)):
            if sum(a) in E and sum(P)-sum(a) in E:return False
    return True

def sparse(E):
    if not E:return True
    V=0
    for e in E:V|=e
    if len(E)>V.bit_count()-2:return False
    if len(E)<5:return True
    return True # stronger check separately

def fmt(E):
    return ' '.join(''.join('0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ'[x.bit_length()-1] for x in bits(e)) for e in E)

if __name__=='__main__':
    print('masks',len(list(rows())))
    Q=list(combs())
    print('graphs',len(Q))
    print(Counter((len(A),sum(u.bit_count()==3 for u in A),len(E),C.count(None)) for E,C,M,A in Q))
    for E,C,M,A in Q[:10]:print(fmt(E), C)
