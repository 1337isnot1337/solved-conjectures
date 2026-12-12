from wprobe import *
def bad(E):
 V,P,s=shad(E)
 mask={p:s[a]|s[b] for p in P for a,b in [tuple(bits(p))]}
 for e,f in combinations(P,2):
    if e&f:continue
    I=mask[e]&mask[f]
    if not I: continue
    W=[x for x in s if not s[x]&I]
    if len(W)>=2:yield e,f,W

def F(H):
 for p in degree(H):
    for a,b,c in combinations([g^p for g in H if g&p],3):
        S=a|b|c
        if any((S^e) in H for e in H if e&S==e):return True
 return False
def label(g):
 return '.'.join(str(k.bit_length()-1) for k in sorted(bits(g)))
def ext(E):
 D=degree(E)
 x=max(D)*2
 for p,q,W in bad(E):
    for a,b in combinations(W,2):
        m=a|b;K=E+(p|x,q|x)
        H=K+(a|2*x|x,b|4*x|x,2*x|4*x|8*x)
        print(*(label(g) for g in (p,q,m)),[D[v]for v in bits(p|q|m)],'ext',F(H),twinF(H),'old',any(m&e==m for e in E),'added',F(K+(m|x,)),twinF(K+(m|x,)))
if __name__=='__main__':
 G=set()
 for n,m,t,H in cases11():
    w=42*t-11*n-8*m
    if w<2:continue
    E=tuple(sum(1<<i for i in e)for e in H)
    d=degree(E)
    k=(n,min(d.values()),max(d.values()))
    if k in G:continue
    G.add(k)
    if n==17 or n==10 and min(d.values())==1 or n==21:
        print(k,' '.join(map(label,E)))
        ext(E)
    covers.cache_clear()
